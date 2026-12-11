import Target

/-!
Disproof of the predicted conformal limit for the lowest N = 3 quasienergy.

Suppose `3m · ε_1(3m) → π · 2√3 · 7/6`. Put `v m = m · ε_1(3m)`, so `v m → u₀ = 7π / (3√3)`.

* Scaling identity: with `Q m u = Σ_k (-1)^k u^(3k) C(m+2+2k, 3k+2) / m^(3k+2)`, the root
  `(ε^3)⁻¹` of `P_(3m)` gives `Q m (m ε) = 0`, so `Q m (v m) = 0` for large `m`.
* Dominated convergence: `Q m (v m) → F u₀`, where `F u = Σ_k (-1)^k u^(3k) / (3k+2)!`.
* `F u₀ > 0`: `u₀ ∈ [4.2321, 4.2323]`, and on this interval the first six terms of the
  alternating series already give a positive lower bound.

The contradiction `0 = F u₀ > 0` refutes the claim for `i = 1`.

The argument and the Lean proof follow the frozen declaration
`D5.S3.Quantum.SpinChains.AlcarazRamosConformalTowerRefutation.result` of
the-omega-institute/trureturing at commit b253d330cf4d798996da941c53ba792e34f46e40
(Apache License 2.0). Changes: stated against this topic's frozen `AlcarazRamosConformalTower`
definitions, and auxiliary declarations carry the prefix `ar_`.
-/

open AlcarazRamosConformalTower
open Filter Topology

open Finset Polynomial
open scoped BigOperators

private theorem ar_poly_coeff (n j : ℕ) : (poly n).coeff j = (-1 : ℝ)^j * ((n - 2*j).choose j : ℝ) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · cases j <;> simp [poly, Polynomial.coeff_one]
    · cases j with
      | zero => simp [poly, Polynomial.coeff_one]
      | succ j => simp [poly, Polynomial.coeff_one, Nat.choose_eq_zero_of_lt (show 1 - 2*(j+1) < j+1 by omega)]
    · cases j with
      | zero => simp [poly, Polynomial.coeff_one]
      | succ j => simp [poly, Polynomial.coeff_one, Nat.choose_eq_zero_of_lt (show 2 - 2*(j+1) < j+1 by omega)]
    · cases j with
      | zero => simp [poly, ih (n+2) (by omega) 0, ih n (by omega) 0]
      | succ j =>
        rw [poly, coeff_sub, coeff_X_mul,
          ih (n+2) (by omega) (j+1), ih n (by omega) j]
        by_cases hj : j = 0
        · subst j
          simp only [pow_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one]
          simp only [show n+2-2*(0+1)=n by omega,
            show n+3-2*(0+1)=n+1 by omega]
          simp
          <;> ring
        · by_cases hn : 2*(j+1) ≤ n+2
          · have hA : n+3-2*(j+1) = (n+2-2*(j+1))+1 := Nat.succ_sub hn
            have hB : n-2*j = n+2-2*(j+1) := by omega
            rw [hA, hB, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
            ring
          · have h0 : n+2-2*(j+1) = 0 := by omega
            have h1 : n-2*j = 0 := by omega
            have hlt : n+3-2*(j+1) < j+1 := by omega
            simp [h0, h1, Nat.choose_eq_zero_of_lt (show 0 < j by omega), hj, Nat.choose_eq_zero_of_lt hlt]

open Polynomial Finset
open scoped BigOperators

private theorem ar_P_closed (m : ℕ) : P (3*m) =
    ∑ j ∈ range (m+1), monomial j ((-1:ℝ)^j * ((3*m+2-2*j).choose j : ℝ)) := by
  ext j
  rw [P, ar_poly_coeff]
  simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private theorem ar_P_eval_closed (m : ℕ) (z : ℝ) : (P (3*m)).eval z =
    ∑ j ∈ range (m+1), (-1:ℝ)^j * ((3*m+2-2*j).choose j : ℝ) * z^j := by
  simp [ar_P_closed, eval_finsetSum, eval_monomial]

open Polynomial Finset
open scoped BigOperators
private noncomputable def ar_Q (m : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), (-1:ℝ)^k * u^(3*k) * ((m+2+2*k).choose (3*k+2):ℝ) /
    (m:ℝ)^(3*k+2)

private lemma ar_reverse_sign (m k : ℕ) (hk : k ≤ m) :
    (-1:ℝ)^m * (-1:ℝ)^(m-k) = (-1:ℝ)^k := by
  have hm := congrArg (fun t : ℕ => (-1:ℝ)^t) (show m=k+(m-k) by omega)
  rw [pow_add] at hm
  rw [hm, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

private lemma ar_reverse_power (m k : ℕ) (hk : k ≤ m) (e : ℝ) (he : e ≠ 0) :
    e^(3*m) * ((e^3)⁻¹)^(m-k) = e^(3*k) := by
  rw [← inv_pow, ← pow_mul]
  rw [show 3*m = 3*k + 3*(m-k) by omega, pow_add]
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ he, one_pow, mul_one]

private lemma ar_reversed_choose (m k : ℕ) (hk : k ≤ m) :
    (3*m+2-2*(m-k)).choose (m-k) = (m+2+2*k).choose (3*k+2) := by
  rw [show 3*m+2-2*(m-k) = m+2+2*k by omega]
  have h := Nat.choose_symm (show m-k ≤ m+2+2*k by omega)
  simpa only [show m+2+2*k-(m-k)=3*k+2 by omega] using h.symm

private theorem ar_scaling_identity (m : ℕ) (hm : 0 < m) (e : ℝ) (he : 0 < e) :
    ar_Q m ((m:ℝ)*e) = (-1:ℝ)^m * e^(3*m) * (P (3*m)).eval ((e^3)⁻¹) / (m:ℝ)^2 := by
  rw [ar_Q, ar_P_eval_closed, mul_sum, sum_div]
  rw [← sum_range_reflect (fun j =>
    (-1:ℝ)^m * e^(3*m) * ((-1:ℝ)^j * ((3*m+2-2*j).choose j:ℝ) * ((e^3)⁻¹)^j) / (m:ℝ)^2) (m+1)]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := mem_range_succ_iff.mp hk
  simp only [Nat.add_sub_cancel, ar_reversed_choose m k hkm]
  have hs := ar_reverse_sign m k hkm
  have hp := ar_reverse_power m k hkm e he.ne'
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc
    _ = (-1:ℝ)^k * e^(3*k) * ((m+2+2*k).choose (3*k+2):ℝ) / (m:ℝ)^2 := by
      rw [mul_pow, pow_add]
      field_simp [hn]
    _ = _ := by rw [← hs, ← hp]; ring

open Filter Topology

private theorem ar_shifted_choose_limit (c k : ℕ) :
    Tendsto (fun m : ℕ => ((m+c).choose k : ℝ) / (m:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have hshift : Tendsto (fun m : ℕ => m+c) atTop atTop := tendsto_add_atTop_nat c
  have hbase := (isEquivalent_choose k).comp_tendsto hshift
  have he := hbase.div (Asymptotics.IsEquivalent.refl (u := fun m : ℕ => (m:ℝ)^k))
  apply (Asymptotics.IsEquivalent.tendsto_nhds_iff he).mpr
  have hratio : Tendsto (fun m : ℕ => ((m+c : ℕ):ℝ)/(m:ℝ)) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, one_mul, zero_add, add_zero, div_one, add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (c:ℝ) 0 1 (d:=1) (by norm_num : (1:ℝ) ≠ 0))
  have htarget : Tendsto (fun m : ℕ => (((m+c:ℕ):ℝ)/(m:ℝ))^k/(k.factorial:ℝ))
      atTop (𝓝 (1/(k.factorial:ℝ))) := by
    simpa only [one_pow] using (hratio.pow k).div_const (k.factorial:ℝ)
  convert htarget using 1
  funext m
  change (((m+c:ℕ):ℝ)^k/(k.factorial:ℝ))/(m:ℝ)^k = (((m+c:ℕ):ℝ)/(m:ℝ))^k/(k.factorial:ℝ)
  simp only [div_pow]
  ring

open Filter Topology Finset
open scoped BigOperators
private noncomputable def ar_Fseries (u : ℝ) : ℝ := ∑' k : ℕ, (-1:ℝ)^k * u^(3*k) / ((3*k+2).factorial:ℝ)

private lemma ar_factorial_subseries_summable (u : ℝ) (hu : u ≠ 0) :
    Summable (fun k : ℕ => u^(3*k) / ((3*k+2).factorial:ℝ)) := by
  have h := (Real.summable_pow_div_factorial u).comp_injective
    (show Function.Injective (fun k : ℕ => 3*k+2) by intro a b h; dsimp at h; omega)
  convert h.mul_left (u^2)⁻¹ using 1
  ext k
  dsimp only [Function.comp_apply]
  rw [pow_add]
  field_simp [hu]

private lemma ar_alternating_summable (u : ℝ) (hu : u ≠ 0) :
    Summable (fun k : ℕ => (-1:ℝ)^k * u^(3*k) / ((3*k+2).factorial:ℝ)) := by
  simpa only [mul_div_assoc] using (ar_factorial_subseries_summable u hu).alternating

private lemma ar_term_decreases (u : ℝ) (hu : 0 ≤ u) (hu5 : u ≤ 5) (k : ℕ) (hk : 1 ≤ k) :
    u^(3*(k+1)) / ((3*(k+1)+2).factorial:ℝ) ≤
      u^(3*k) / ((3*k+2).factorial:ℝ) := by
  have hfact : (0:ℝ) < ((3*k+2).factorial:ℝ) := by positivity
  have hc : (u^3:ℝ) ≤ 125 := by
    have hh := pow_le_pow_left₀ hu hu5 3
    norm_num at hh
    exact hh
  have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  let D : ℝ := (3*k+5:ℝ)*(3*k+4)*(3*k+3)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hp : (125:ℝ) ≤ D := by
    dsimp [D]
    calc
      (125:ℝ) ≤ 8*7*6 := by norm_num
      _ ≤ (3*k+5:ℝ)*(3*k+4)*(3*k+3) := by gcongr <;> linarith
  have hnum : 3*(k+1)+2 = (3*k+2)+1+1+1 := Nat.add_left_inj.mpr rfl
  have hfac : ((3*(k+1)+2).factorial:ℝ) = D*((3*k+2).factorial:ℝ) := by
    rw [hnum, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    dsimp [D]
    ring
  rw [hfac, show 3*(k+1)=3*k+3 by omega, pow_add]
  calc
    _ ≤ (u^(3*k)*D)/(D*((3*k+2).factorial:ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc.trans hp) (pow_nonneg hu _)) (by positivity)
    _ = _ := by field_simp [hDpos.ne']

private lemma ar_six_terms_lower (u : ℝ) (hu : 0 < u) (hu5 : u ≤ 5) :
    (∑ k ∈ range 6, (-1:ℝ)^k*u^(3*k)/((3*k+2).factorial:ℝ)) ≤ ar_Fseries u := by
  let a : ℕ → ℝ := fun k => u^(3*(k+6))/((3*(k+6)+2).factorial:ℝ)
  have ha : Summable a := by
    exact (summable_nat_add_iff (f := fun k : ℕ => u^(3*k)/((3*k+2).factorial:ℝ)) 6).2
      (ar_factorial_subseries_summable u hu.ne')
  have hmono : Antitone a := antitone_nat_of_succ_le (fun k => by
    change u^(3*(k+1+6))/((3*(k+1+6)+2).factorial:ℝ) ≤
      u^(3*(k+6))/((3*(k+6)+2).factorial:ℝ)
    rw [show k+1+6 = (k+6)+1 by omega]
    exact ar_term_decreases u hu.le hu5 (k+6) (by omega))
  have htail := hmono.alternating_series_le_tendsto ha.tendsto_alternating_series_tsum 0
  have hs := (ar_alternating_summable u hu.ne').sum_add_tsum_nat_add 6
  have hshift : (∑' k : ℕ, (-1:ℝ)^k * a k) =
      ∑' k : ℕ, (-1:ℝ)^(k+6)*u^(3*(k+6))/((3*(k+6)+2).factorial:ℝ) := by
    apply tsum_congr
    intro k
    simp only [a, pow_add, show (-1:ℝ)^6 = 1 by norm_num, mul_one, mul_div_assoc]
  rw [hshift] at htail
  unfold ar_Fseries
  rw [← hs]
  exact le_add_of_nonneg_right (by simpa only [Nat.mul_zero, sum_range_zero] using htail)

private lemma ar_interval_series_positive (u : ℝ) (hl : (42321:ℝ)/10000 ≤ u)
    (hr : u ≤ (42323:ℝ)/10000) : 0 < ar_Fseries u := by
  have hu : 0 < u := by linarith
  have h := ar_six_terms_lower u hu (by linarith)
  have h3 := pow_le_pow_left₀ hu.le hr 3
  have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 42321/10000) hl 6
  have h9 := pow_le_pow_left₀ hu.le hr 9
  have h12 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 42321/10000) hl 12
  have h15 := pow_le_pow_left₀ hu.le hr 15
  norm_num [sum_range_succ, Nat.factorial] at h
  norm_num at h3 h6 h9 h12 h15
  linarith

private noncomputable def ar_predictedU : ℝ := 7*Real.pi/(3*Real.sqrt 3)

private lemma ar_predicted_interval : (42321:ℝ)/10000 ≤ ar_predictedU ∧ ar_predictedU ≤ (42323:ℝ)/10000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg (3:ℝ)
  have hsl : (173205:ℝ)/100000 ≤ Real.sqrt 3 := by nlinarith
  have hsr : Real.sqrt 3 ≤ (173206:ℝ)/100000 := by nlinarith
  have hp : (0:ℝ) < 3*Real.sqrt 3 := by positivity
  unfold ar_predictedU
  constructor
  · apply (le_div_iff₀ hp).2
    linarith [Real.pi_gt_d6]
  · apply (div_le_iff₀ hp).2
    linarith [Real.pi_lt_d6]

private lemma ar_predicted_series_positive : 0 < ar_Fseries ar_predictedU := by
  exact ar_interval_series_positive ar_predictedU ar_predicted_interval.1 ar_predicted_interval.2

open Polynomial

private theorem ar_quasienergy_root (M : ℕ) (h : 0 < quasienergy M 1) :
    ∃ z : ℝ, 0 < z ∧ (P M).eval z = 0 ∧ quasienergy M 1 = z^(-(1/3:ℝ)) := by
  generalize hr : (((P M).roots.filter (fun z => 0 < z)).sort (· ≥ ·)) = l
  cases l with
  | nil =>
    norm_num [quasienergy, hr] at h
  | cons z zs =>
    have hmem : z ∈ (((P M).roots.filter (fun z => 0 < z)).sort (· ≥ ·)) := by
      rw [hr]
      exact List.mem_cons_self
    simp only [Multiset.mem_sort, Multiset.mem_filter] at hmem
    refine ⟨z, hmem.2, isRoot_of_mem_roots hmem.1, ?_⟩
    simp [quasienergy, hr]

private lemma ar_inverse_cube_rpow (z : ℝ) (hz : 0 < z) : (z^(-(1/3:ℝ)))^3 = z⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  norm_num
  exact Real.rpow_neg_one z

private theorem ar_quasienergy_eval_zero (M : ℕ) (h : 0 < quasienergy M 1) :
    (P M).eval (((quasienergy M 1)^3)⁻¹) = 0 := by
  obtain ⟨z, hz, he, hq⟩ := ar_quasienergy_root M h
  rw [hq, ar_inverse_cube_rpow z hz, inv_inv]
  exact he

open Finset
open scoped BigOperators
private noncomputable def ar_qterm (m : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  (-1:ℝ)^k * u^(3*k) * (((m+2+2*k).choose (3*k+2):ℝ) / (m:ℝ)^(3*k+2))

private lemma ar_Q_eq_tsum (m : ℕ) (u : ℝ) : ar_Q m u = ∑' k : ℕ, ar_qterm m u k := by
  symm
  rw [tsum_eq_sum (s := range (m+1)) (fun k hk => ?_)]
  · unfold ar_Q
    apply sum_congr rfl
    intro k hk
    simp only [ar_qterm, mul_div_assoc]
  · have hkm : m < k := by simp only [mem_range] at hk; omega
    simp only [ar_qterm, Nat.choose_eq_zero_of_lt (show m+2+2*k < 3*k+2 by omega),
      Nat.cast_zero, zero_div, mul_zero]

private lemma ar_coefficient_bound (m k : ℕ) (hm : 0 < m) :
    ((m+2+2*k).choose (3*k+2):ℝ) / (m:ℝ)^(3*k+2) ≤
      5^(3*k+2) / ((3*k+2).factorial:ℝ) := by
  by_cases hk : k ≤ m
  · have hn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hnpos : (0:ℝ) < m := Nat.cast_pos'.mpr hm
    have htop : ((m+2+2*k:ℕ):ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast (show m+2+2*k ≤ 5*m by omega)
    calc
      _ ≤ (((m+2+2*k:ℕ):ℝ)^(3*k+2) / ((3*k+2).factorial:ℝ)) / (m:ℝ)^(3*k+2) :=
        div_le_div_of_nonneg_right (Nat.choose_le_pow_div (3*k+2) (m+2+2*k)) (by positivity)
      _ ≤ ((5*(m:ℝ))^(3*k+2) / ((3*k+2).factorial:ℝ)) / (m:ℝ)^(3*k+2) := by gcongr
      _ = _ := by rw [mul_pow]; field_simp [hn]
  · rw [Nat.choose_eq_zero_of_lt (show m+2+2*k < 3*k+2 by omega)]
    simp only [Nat.cast_zero, zero_div]
    positivity

private noncomputable def ar_majorant (k : ℕ) : ℝ :=
  5^(3*k+2)*5^(3*k)/((3*k+2).factorial:ℝ)

private lemma ar_majorant_summable : Summable ar_majorant := by
  have h := ar_factorial_subseries_summable 25 (by norm_num)
  convert h.mul_left 25 using 1
  ext k
  have hp : (25:ℝ)^(3*k) = 5^(3*k)*5^(3*k) := by rw [← mul_pow]; norm_num
  rw [hp]
  simp only [ar_majorant, pow_add]
  norm_num
  ring

private lemma ar_qterm_bound (m k : ℕ) (hm : 0 < m) (u : ℝ) (hu : |u| ≤ 5) :
    ‖ar_qterm m u k‖ ≤ ar_majorant k := by
  have hc : (0:ℝ) ≤ ((m+2+2*k).choose (3*k+2):ℝ)/(m:ℝ)^(3*k+2) := by positivity
  calc
    _ = |u|^(3*k) * (((m+2+2*k).choose (3*k+2):ℝ)/(m:ℝ)^(3*k+2)) := by
      simp only [ar_qterm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_eq_abs, abs_of_nonneg hc]
    _ ≤ 5^(3*k) * (5^(3*k+2)/((3*k+2).factorial:ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) (ar_coefficient_bound m k hm) hc (by positivity)
    _ = _ := by unfold ar_majorant; ring

private theorem ar_Q_moving_limit (v : ℕ → ℝ) (u : ℝ) (hv : Tendsto v atTop (𝓝 u))
    (hbound : ∀ᶠ m in atTop, |v m| ≤ 5) :
    Tendsto (fun m : ℕ => ar_Q m (v m)) atTop (𝓝 (ar_Fseries u)) := by
  have hp (k : ℕ) : Tendsto (fun m => ar_qterm m (v m) k) atTop
      (𝓝 ((-1:ℝ)^k*u^(3*k)/((3*k+2).factorial:ℝ))) := by
    have hc := ar_shifted_choose_limit (2+2*k) (3*k+2)
    have h := ((hv.pow (3*k)).const_mul ((-1:ℝ)^k)).mul hc
    simpa only [ar_qterm, Nat.add_assoc, div_eq_mul_inv, mul_assoc, one_mul] using h
  have hb : ∀ᶠ m in atTop, ∀ k, ‖ar_qterm m (v m) k‖ ≤ ar_majorant k := by
    filter_upwards [hbound, eventually_ge_atTop 1] with m hm hn k
    exact ar_qterm_bound m k (by omega) (v m) hm
  have hh := tendsto_tsum_of_dominated_convergence ar_majorant_summable hp hb
  simpa only [← ar_Q_eq_tsum, ar_Fseries] using hh

open Filter Topology

private lemma ar_predicted_constant_div_three :
    Real.pi*(2*Real.sqrt 3)*(7/6+(1:ℝ)-1)/3 = ar_predictedU := by
  unfold ar_predictedU
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp
  nlinarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hc
  let v : ℕ → ℝ := fun m => (m:ℝ)*quasienergy (3*m) 1
  have hv : Tendsto v atTop (𝓝 ar_predictedU) := by
    have h := (hc 1 (by omega)).div_const 3
    simp only [Nat.cast_one] at h
    rw [ar_predicted_constant_div_three] at h
    convert h using 1
    funext m
    simp only [v, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hpos : 0 < ar_predictedU :=
    lt_of_lt_of_le (by norm_num) ar_predicted_interval.1
  have hlt : |ar_predictedU| < 5 := by
    rw [abs_of_pos hpos]
    linarith [ar_predicted_interval.2]
  have hbound : ∀ᶠ m in atTop, |v m| ≤ 5 :=
    (hv.abs.eventually (Iio_mem_nhds hlt)).mono (fun _ h => h.le)
  have hz : ∀ᶠ m in atTop, ar_Q m (v m) = 0 := by
    filter_upwards [hv.eventually (Ioi_mem_nhds hpos), eventually_ge_atTop 1] with m hm hm1
    have hmpos : (0:ℝ) < m := Nat.cast_pos'.mpr hm1
    have he : 0 < quasienergy (3*m) 1 := (mul_pos_iff_of_pos_left hmpos).mp hm
    dsimp [v]
    rw [ar_scaling_identity m (by omega) _ he, ar_quasienergy_eval_zero _ he, mul_zero, zero_div]
  have hzero : Tendsto (fun m => ar_Q m (v m)) atTop (𝓝 (0:ℝ)) :=
    (tendsto_congr' hz).2 tendsto_const_nhds
  have heq := tendsto_nhds_unique (ar_Q_moving_limit v _ hv hbound) hzero
  exact (ne_of_gt ar_predicted_series_positive) heq


