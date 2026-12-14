import Target

open Set Filter Topology
open scoped BigOperators

private noncomputable def Gurland.zetaTerm (u : ℝ) (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + (1 + u)) ^ 2

private theorem Gurland.zetaTerm_pos {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    0 < Gurland.zetaTerm u k := by
  unfold Gurland.zetaTerm
  positivity

private theorem Gurland.zetaTerm_antitone {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (k : ℕ) :
    Gurland.zetaTerm v k < Gurland.zetaTerm u k := by
  unfold Gurland.zetaTerm
  apply one_div_lt_one_div_of_lt (by positivity)
  gcongr

private theorem Gurland.zeta_summable {u : ℝ} (hu : 0 ≤ u) :
    Summable (Gurland.zetaTerm u) := by
  have h : Summable (Gurland.zetaTerm 0) := by
    obtain hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
    change Summable (fun k : ℕ => 1 / ((k : ℝ) + (1 + 0)) ^ 2)
    simpa only [Nat.cast_add, Nat.cast_one, add_zero] using (summable_nat_add_iff 1).mpr hs
  apply h.of_nonneg_of_le (fun k => (Gurland.zetaTerm_pos hu k).le)
  intro k
  rcases hu.eq_or_lt with hzero | hpos
  · rw [← hzero]
  · exact (Gurland.zetaTerm_antitone le_rfl hpos k).le

private noncomputable def Gurland.zeta (u : ℝ) : ℝ :=
  ∑' k : ℕ, Gurland.zetaTerm u k

private theorem Gurland.zeta_strictAnti : StrictAntiOn Gurland.zeta (Ici 0) := by
  intro u hu v hv huv
  exact Summable.tsum_lt_tsum (fun k => (Gurland.zetaTerm_antitone hu huv k).le)
    (Gurland.zetaTerm_antitone hu huv 0) (Gurland.zeta_summable hv) (Gurland.zeta_summable hu)

private theorem Gurland.zeta_continuous : ContinuousOn Gurland.zeta (Ici 0) := by
  unfold Gurland.zeta
  refine continuousOn_tsum (f := fun k u => Gurland.zetaTerm u k) ?_
    (Gurland.zeta_summable le_rfl) ?_
  · intro k
    unfold Gurland.zetaTerm
    refine continuousOn_const.div (by fun_prop) ?_
    intro u hu
    have hu' : 0 ≤ u := hu
    positivity
  · intro k u hu
    have hp := Gurland.zetaTerm_pos hu k
    rw [Real.norm_eq_abs, abs_of_pos hp]
    rcases (show 0 ≤ u from hu).eq_or_lt with hzero | hpos
    · rw [← hzero]
    · exact (Gurland.zetaTerm_antitone le_rfl hpos k).le

private noncomputable def Gurland.logTerm (x y : ℝ) (k : ℕ) : ℝ :=
  let a := (x + y) / 2
  let d := (x - y) / 2
  (-Real.log (1 - d ^ 2 / ((k : ℝ) + (1 + a)) ^ 2))

private theorem Gurland.logTerm_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (k : ℕ) :
    ((x-y)/2)^2 * Gurland.zetaTerm ((x+y)/2) k < Gurland.logTerm x y k ∧
    Gurland.logTerm x y k < ((x-y)/2)^2 * Gurland.zetaTerm (Real.sqrt (x*y)) k := by
  let a := (x + y) / 2
  let d := (x-y)/2
  let g := Real.sqrt (x*y)
  let K : ℝ := (k : ℝ) + 1
  have hK : 0 < K := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hKa : 0 < K + a := add_pos hK ha
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos hx hy)
  have hg2 : g^2 = x*y := Real.sq_sqrt (mul_pos hx hy).le
  have hga : g ≤ a := by
    apply le_of_sq_le_sq _ ha.le
    rw [hg2]
    dsimp [a]
    nlinarith [sq_nonneg (x-y)]
  have hD : (K+a)^2 - d^2 = (K+x)*(K+y) := by dsimp [a,d]; ring
  have hden : 0 < (K+a)^2 - d^2 := by
    rw [hD]
    exact mul_pos (add_pos hK hx) (add_pos hK hy)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact div_ne_zero (sub_ne_zero.mpr hxy) (by norm_num)
  let z := d^2 / (K+a)^2
  have hz : 0 < z := div_pos (sq_pos_of_ne_zero hd) (pow_pos hKa _)
  have hz' : z < 1 := (div_lt_one (pow_pos hKa _)).2 (by linarith)
  have h1 : z < -Real.log (1-z) := by
    have h := Real.log_lt_sub_one_of_pos (sub_pos.mpr hz') (by linarith : 1-z ≠ 1)
    linarith
  have h2 : -Real.log (1-z) < z / (1-z) := by
    have hne : (1-z)⁻¹ ≠ 1 := by
      intro he
      have := congrArg (fun w : ℝ => w⁻¹) he
      simp at this
      linarith
    have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hz')) hne
    rw [Real.log_inv] at h
    convert h using 1
    field_simp [(sub_pos.mpr hz').ne']
    ring
  have hprod : (K+g)^2 ≤ (K+a)^2-d^2 := by
    rw [hD]
    have h := mul_nonneg hK.le (sub_nonneg.mpr hga)
    dsimp [a] at h
    nlinarith only [h, hg2]
  have h3 : z / (1-z) ≤ d^2 / (K+g)^2 := by
    calc
      _ = d^2 / ((K+a)^2-d^2) := by
        dsimp [z]
        field_simp [hKa.ne', hden.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (add_pos hK hg) _) hprod
  have hKadd (u : ℝ) : (k : ℝ) + (1+u) = K+u := by dsimp [K]; ring
  unfold Gurland.logTerm Gurland.zetaTerm
  simp only [hKadd, mul_one_div]
  exact ⟨h1,h2.trans_le h3⟩

private theorem Gurland.logTerm_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    Gurland.logTerm x y k =
      2 * Real.log (1 + (x+y)/2 + (k : ℝ)) -
      Real.log (1+x+(k : ℝ)) - Real.log (1+y+(k : ℝ)) := by
  have h1 : 0 < 1+x+(k : ℝ) := by positivity
  have h2 : 0 < 1+y+(k : ℝ) := by positivity
  have h3 : 0 < 1+(x+y)/2+(k : ℝ) := by positivity
  unfold Gurland.logTerm
  dsimp only
  have h : 1 - ((x-y)/2)^2 / ((k : ℝ)+(1+(x+y)/2))^2 =
      ((1+x+(k : ℝ)) * (1+y+(k : ℝ))) / (1+(x+y)/2+(k : ℝ))^2 := by
    rw [add_comm (k : ℝ)]
    field_simp [h3.ne']
    ring
  rw [h, Real.log_div (mul_pos h1 h2).ne' (pow_pos h3 _).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_pow]
  norm_num
  ring

private noncomputable def Gurland.logRatio (x y : ℝ) : ℝ :=
  Real.log (Real.Gamma (1+x) * Real.Gamma (1+y) /
    Real.Gamma (1+(x+y)/2)^2)

private theorem Gurland.logRatio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : Summable (Gurland.logTerm x y)) :
    Gurland.logRatio x y = ∑' k, Gurland.logTerm x y k := by
  let a := (x+y)/2
  have h1 : 0 < 1+x := by positivity
  have h2 : 0 < 1+y := by positivity
  have h3 : 0 < 1+a := by dsimp [a]; positivity
  have hsum :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1), Gurland.logTerm x y k)
        atTop (𝓝 (Gurland.logRatio x y)) := by
    have h := ((Real.BohrMollerup.tendsto_log_gamma h1).add
      (Real.BohrMollerup.tendsto_log_gamma h2)).sub
      ((Real.BohrMollerup.tendsto_log_gamma h3).const_mul 2)
    have he : Real.log (Real.Gamma (1+x)) + Real.log (Real.Gamma (1+y)) -
        2 * Real.log (Real.Gamma (1+a)) = Gurland.logRatio x y := by
      unfold Gurland.logRatio
      rw [Real.log_div (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2)).ne'
        (pow_pos (Real.Gamma_pos_of_pos h3) _).ne',
        Real.log_mul (Real.Gamma_pos_of_pos h1).ne' (Real.Gamma_pos_of_pos h2).ne',
        Real.log_pow]
      rfl
    rw [he] at h
    apply h.congr
    intro n
    dsimp only [Real.BohrMollerup.logGammaSeq]
    simp_rw [Gurland.logTerm_eq hx hy, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [a]
    ring
  exact tendsto_nhds_unique hsum (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

private theorem Gurland.logRatio_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ((x-y)/2)^2 * Gurland.zeta ((x+y)/2) < Gurland.logRatio x y ∧
    Gurland.logRatio x y < ((x-y)/2)^2 * Gurland.zeta (Real.sqrt (x*y)) := by
  let d := ((x-y)/2)^2
  let a := (x+y)/2
  let g := Real.sqrt (x*y)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hA := (Gurland.zeta_summable ha).mul_left d
  have hG := (Gurland.zeta_summable hg).mul_left d
  have hb (k : ℕ) := Gurland.logTerm_bounds hx hy hxy k
  have hs : Summable (Gurland.logTerm x y) := hG.of_nonneg_of_le
    (fun k => (mul_nonneg (sq_nonneg _) (Gurland.zetaTerm_pos ha k).le).trans (hb k).1.le)
    (fun k => (hb k).2.le)
  have hL := Summable.tsum_lt_tsum (fun k => (hb k).1.le) (hb 0).1 hA hs
  have hU := Summable.tsum_lt_tsum (fun k => (hb k).2.le) (hb 0).2 hs hG
  rw [tsum_mul_left, ← Gurland.logRatio_eq hx hy hs] at hL hU
  exact ⟨hL,hU⟩


private noncomputable def Gurland.width (g a : ℝ) (n : ℕ) : ℝ :=
  (a-g) / ((n : ℝ)+1)

private noncomputable def Gurland.point (g a : ℝ) (n k : ℕ) : ℝ :=
  g + ((k : ℝ)+1) * Gurland.width g a n

private theorem Gurland.point_last (g a : ℝ) (n : ℕ) : Gurland.point g a n n = a := by
  unfold Gurland.point Gurland.width
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

private theorem Gurland.point_mono {g a : ℝ} (h : g ≤ a) (n : ℕ) :
    Monotone (Gurland.point g a n) := by
  intro i j hij
  unfold Gurland.point
  gcongr
  exact div_nonneg (sub_nonneg.mpr h) (by positivity)

private theorem Gurland.point_mem {g a : ℝ} (h : g ≤ a) (n k : ℕ) (hk : k ≤ n) :
    Gurland.point g a n k ∈ Icc g a := by
  refine ⟨?_, ?_⟩
  · unfold Gurland.point
    have hh : 0 ≤ Gurland.width g a n := div_nonneg (sub_nonneg.mpr h) (by positivity)
    linarith only [mul_nonneg (by positivity : 0 ≤ (k : ℝ)+1) hh]
  · simpa only [Gurland.point_last] using Gurland.point_mono h n hk

private theorem Gurland.grid_bracket {g a t L : ℝ} {F : ℝ → ℝ}
    (ht : t ∈ Icc g a) (htF : F t = L) (hF : StrictAntiOn F (Icc g a)) (n : ℕ) :
    let E := g + Gurland.width g a n * (∑ k ∈ Finset.range (n+1),
      if L < F (Gurland.point g a n k) then (1 : ℝ) else 0)
    E ≤ t ∧ t ≤ E + Gurland.width g a n := by
  classical
  have hga : g ≤ a := ht.1.trans ht.2
  let P := fun k => t ≤ Gurland.point g a n k
  have hex : ∃ k, P k := ⟨n, by simpa [P, Gurland.point_last] using ht.2⟩
  let j := Nat.find hex
  have hj : t ≤ Gurland.point g a n j := Nat.find_spec hex
  have hjn : j ≤ n := Nat.find_min' hex (by simpa [P, Gurland.point_last] using ht.2)
  have hjlt (k : ℕ) : Gurland.point g a n k < t ↔ k < j := by
    refine ⟨?_, fun h => lt_of_not_ge (Nat.find_min hex h)⟩
    intro h
    by_contra! hk
    exact h.not_ge (hj.trans (Gurland.point_mono hga n hk))
  have hind (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      L < F (Gurland.point g a n k) ↔ k < j := by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← hjlt, ← htF]
    exact hF.lt_iff_gt ht (Gurland.point_mem hga n k hkn)
  have hcount : (∑ k ∈ Finset.range (n+1), if L < F (Gurland.point g a n k) then (1 : ℝ) else 0) =
      (j : ℝ) := by
    calc
      _ = ∑ k ∈ Finset.range (n+1), if k < j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [hind k hk]
      _ = ∑ _ ∈ Finset.range j, (1 : ℝ) := by
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      _ = _ := by simp
  dsimp only
  rw [hcount]
  constructor
  · cases hcases : j with
    | zero => simpa using ht.1
    | succ j' =>
      have hjlt' : j' < j := by omega
      have h := (hjlt j').2 hjlt'
      unfold Gurland.point at h
      push_cast
      linarith only [h]
  · unfold Gurland.point at hj
    linarith only [hj]

private theorem Gurland.width_zero (g a : ℝ) :
    Tendsto (Gurland.width g a) atTop (𝓝 0) := by
  unfold Gurland.width
  simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a-g)

private theorem Gurland.grid_limit {g a t : ℝ} {E : ℕ → ℝ}
    (h : ∀ n, E n ≤ t ∧ t ≤ E n + Gurland.width g a n) :
    Tendsto E atTop (𝓝 t) := by
  have hlim : Tendsto (fun n => t - Gurland.width g a n) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (Gurland.width_zero g a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ fun n => (h n).1
  intro n
  linarith [(h n).2]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro x y hx hy
  dsimp only
  by_cases hxy : x = y
  · subst y
    have hA : (x+x)/2 = x := by ring
    have hΓ := (Real.Gamma_pos_of_pos (by positivity : 0 < 1+x)).ne'
    refine ⟨x, ?_⟩
    simp [hA, ← pow_two, Real.sqrt_sq hx.le, hΓ]
    exact fun u hu hv => le_antisymm hv hu
  let g := Real.sqrt (x*y)
  let a := (x+y)/2
  let m := (g+a)/2
  let d := ((x-y)/2)^2
  let F := fun u => d * Gurland.zeta u
  let L := Gurland.logRatio x y
  let E : ℕ → ℝ := fun n => g + Gurland.width g a n * (∑ k ∈ Finset.range (n+1),
    if L < F (Gurland.point g a n k) then (1 : ℝ) else 0)
  change ∃ t, g ≤ t ∧ t ≤ a ∧ F t = L ∧
    (∀ u, g ≤ u → u ≤ a → F u = L → u = t) ∧ (x ≠ y → g < t ∧ t < a) ∧
    (x = y → t = x ∧ |t-m| = 0) ∧
    (t < m ↔ F m < L) ∧ (t = m ↔ F m = L) ∧ (m < t ↔ L < F m) ∧
    (∀ n, E n ≤ t ∧ t ≤ E n + Gurland.width g a n) ∧
    Tendsto E atTop (𝓝 t) ∧ Tendsto (fun n => |E n-m|) atTop (𝓝 |t-m|)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have hga : g < a := by
    by_contra! h
    have hsq := pow_le_pow_left₀ ha.le h 2
    change a^2 ≤ (Real.sqrt (x*y))^2 at hsq
    rw [Real.sq_sqrt (mul_pos hx hy).le] at hsq
    dsimp [a] at hsq
    nlinarith only [hsq, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have hd : 0 < d := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hxy) (by norm_num))
  have hF : StrictAntiOn F (Icc g a) := fun u hu v hv huv =>
    mul_lt_mul_of_pos_left (Gurland.zeta_strictAnti (hg.trans hu.1) (hg.trans hv.1) huv) hd
  have hcont : ContinuousOn F (Icc g a) :=
    continuousOn_const.mul (Gurland.zeta_continuous.mono fun u hu => hg.trans hu.1)
  have hb : F a < L ∧ L < F g := Gurland.logRatio_bounds hx hy hxy
  obtain ⟨t, ht, htF⟩ := intermediate_value_Icc' hga.le hcont (show L ∈ Icc (F a) (F g) from ⟨hb.1.le,hb.2.le⟩)
  have hm : m ∈ Icc g a := by
    dsimp [m]
    constructor <;> linarith [hga]
  have hbr (n : ℕ) : E n ≤ t ∧ t ≤ E n + Gurland.width g a n :=
    Gurland.grid_bracket ht htF hF n
  have hE : Tendsto E atTop (𝓝 t) := Gurland.grid_limit hbr
  refine ⟨t, ht.1, ht.2, htF, ?_, ?_, fun h => (hxy h).elim, ?_, ?_, ?_, hbr, hE,
    (hE.sub_const m).abs⟩
  · intro u hu hv huF
    exact hF.injOn ⟨hu,hv⟩ ht (huF.trans htF.symm)
  · intro _
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro h
      exact hb.2.ne (h ▸ htF.symm)
    · intro h
      exact hb.1.ne (h ▸ htF)
  · rw [← htF, hF.lt_iff_gt hm ht]
  · rw [← htF, hF.eq_iff_eq hm ht]
  · rw [← htF, hF.lt_iff_gt ht hm]
