import LargeCharacteristic.LimitLemma.TauLemma

noncomputable section

namespace LargeCharacteristic

open Polynomial

private theorem TauGauss.le_of_forall_coe_le (x y : WithTop ℝ)
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  induction y using WithTop.recTopCoe with
  | top => exact le_top
  | coe y =>
    induction x using WithTop.recTopCoe with
    | top =>
      have h1 := h (y + 1) le_top
      rw [WithTop.coe_le_coe] at h1
      linarith
    | coe x => exact h x le_rfl

private theorem TauGauss.eq_of_forall_coe_le_iff (x y : WithTop ℝ)
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x ↔ (a : WithTop ℝ) ≤ y) : x = y :=
  le_antisymm (TauGauss.le_of_forall_coe_le x y fun a => (h a).1)
    (TauGauss.le_of_forall_coe_le y x fun a => (h a).2)

theorem tauGauss_exists {A : Type*} [CommRing A] [IsDomain A] (v : RealValuation A)
    (hnn : ∀ a, 0 ≤ v a) (hfin : ∀ a, a ≠ 0 → v a ≠ ⊤) (t : ℝ) (ht : 0 < t) :
    ∃ V : RealValuation (PowerSeries A),
      (∀ (G : PowerSeries A) (s : ℝ), (s : WithTop ℝ) ≤ V G ↔
        ∀ l : ℕ, ((s - l * t : ℝ) : WithTop ℝ) ≤ v (PowerSeries.coeff l G)) ∧
      (∀ G, G ≠ 0 → V G ≠ ⊤) ∧ (∀ G, 0 ≤ V G) ∧ ∀ a, V (PowerSeries.C a) = v a := by
  obtain ⟨V, hV, hVfin⟩ := tauDerivation_exists_tauValuation v hnn hfin t ht
  refine ⟨V, hV, hVfin, ?_, ?_⟩
  · intro G
    have h0 : ((0 : ℝ) : WithTop ℝ) ≤ V G := by
      rw [hV]
      intro l
      refine le_trans ?_ (hnn _)
      rw [← WithTop.coe_zero, WithTop.coe_le_coe]
      have : (0 : ℝ) ≤ (l : ℝ) * t := mul_nonneg (Nat.cast_nonneg l) ht.le
      linarith
    simpa using h0
  · intro a
    apply TauGauss.eq_of_forall_coe_le_iff
    intro s
    rw [hV]
    constructor
    · intro H
      have h0 := H 0
      simpa using h0
    · intro H l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simpa using H
      · rw [PowerSeries.coeff_C, if_neg hl.ne', AddValuation.map_zero]
        exact le_top

theorem tauGauss_rootSetting {A AO AK : Type*} [CommRing A] [IsDomain A] [CommRing AO]
    [CommRing AK] [IsDomain AK] (RS : RootSetting A AO AK) (hLow : ∀ e, 0 ≤ RS.nuLow e)
    (tK o : ℝ) (htK : 0 < tK) (ho : 0 < o) :
    ∃ RSt : RootSetting (PowerSeries A) (PowerSeries AO) (PowerSeries AK),
      RSt.red = PowerSeries.map RS.red ∧ RSt.incl = PowerSeries.map RS.incl ∧ RSt.R = RS.R ∧
      RSt.Z = RS.Z ∧ RSt.centre = PowerSeries.C RS.centre ∧
      (∀ (G : PowerSeries AK) (s : ℝ), (s : WithTop ℝ) ≤ RSt.nuLow G ↔
        ∀ l : ℕ, ((s - l * tK : ℝ) : WithTop ℝ) ≤ RS.nuLow (PowerSeries.coeff l G)) ∧
      (∀ (G : PowerSeries A) (s : ℝ), (s : WithTop ℝ) ≤ RSt.vb G ↔
        ∀ l : ℕ, ((s - l * tK : ℝ) : WithTop ℝ) ≤ RS.vb (PowerSeries.coeff l G)) ∧
      (∀ (G : PowerSeries A) (s : ℝ), (s : WithTop ℝ) ≤ RSt.ord G ↔
        ∀ l : ℕ, ((s - l * o : ℝ) : WithTop ℝ) ≤ RS.ord (PowerSeries.coeff l G)) ∧
      ∀ (G : PowerSeries A) (s : ℝ), (s : WithTop ℝ) ≤ RSt.nu G ↔
        ∀ l : ℕ, ((s - l * (tK + RS.Z * o) : ℝ) : WithTop ℝ) ≤ RS.nu (PowerSeries.coeff l G) := by
  obtain ⟨VL, hVL, hVLfin, -, -⟩ := tauGauss_exists RS.nuLow hLow RS.nuLow_ne_top tK htK
  obtain ⟨Vb, hVb, hVbfin, hVbnn, -⟩ := tauGauss_exists RS.vb RS.vb_nonneg RS.vb_ne_top tK htK
  obtain ⟨Vo, hVo, hVofin, hVonn, -⟩ := tauGauss_exists RS.ord RS.ord_nonneg RS.ord_ne_top o ho
  have htn : 0 < tK + RS.Z * o := by
    have := mul_nonneg RS.Z_nonneg ho.le
    linarith
  obtain ⟨Vn, hVn, hVnfin, hVnnn, -⟩ := tauGauss_exists RS.nu RS.nu_nonneg RS.nu_ne_top _ htn
  have hsurj : Function.Surjective (PowerSeries.map RS.red) := by
    intro G
    choose f hf using RS.red_surjective
    refine ⟨PowerSeries.mk fun n => f (PowerSeries.coeff n G), ?_⟩
    ext n
    simp [PowerSeries.coeff_map, hf]
  have hinj : Function.Injective (PowerSeries.map RS.incl) := by
    intro G H h
    ext n
    have h1 := congrArg (PowerSeries.coeff n) h
    simp only [PowerSeries.coeff_map] at h1
    exact RS.incl_injective h1
  have hlow : ∀ e : PowerSeries AO, VL (PowerSeries.map RS.incl e) ≤ Vb (PowerSeries.map RS.red e) := by
    intro e
    apply TauGauss.le_of_forall_coe_le
    intro s hs
    rw [hVL] at hs
    rw [hVb]
    intro l
    have h1 := hs l
    rw [PowerSeries.coeff_map] at h1 ⊢
    exact h1.trans (RS.nuLow_le_vb _)
  have hadd : ∀ (a : PowerSeries A) (s t : ℝ), (s : WithTop ℝ) ≤ Vb a → (t : WithTop ℝ) ≤ Vo a →
      ((s + RS.Z * t : ℝ) : WithTop ℝ) ≤ Vn a := by
    intro a s t hs ht
    rw [hVb] at hs
    rw [hVo] at ht
    rw [hVn]
    intro l
    have h1 := RS.add_le_nu _ _ _ (hs l) (ht l)
    have e : s + RS.Z * t - (l : ℝ) * (tK + RS.Z * o) = (s - l * tK) + RS.Z * (t - l * o) := by ring
    rw [e]
    exact h1
  let RSt : RootSetting (PowerSeries A) (PowerSeries AO) (PowerSeries AK) :=
    { red := PowerSeries.map RS.red
      red_surjective := hsurj
      incl := PowerSeries.map RS.incl
      incl_injective := hinj
      R := RS.R
      R_pos := RS.R_pos
      Z := RS.Z
      Z_nonneg := RS.Z_nonneg
      nuLow := VL
      vb := Vb
      ord := Vo
      nu := Vn
      vb_nonneg := hVbnn
      ord_nonneg := hVonn
      nu_nonneg := hVnnn
      vb_ne_top := hVbfin
      ord_ne_top := hVofin
      nu_ne_top := hVnfin
      nuLow_ne_top := hVLfin
      centre := PowerSeries.C RS.centre
      nuLow_le_vb := hlow
      add_le_nu := hadd }
  exact ⟨RSt, rfl, rfl, rfl, rfl, rfl, hVL, hVb, hVo, hVn⟩

private theorem TauGauss.comp_add {S : Type*} [CommRing S] (g : S[X]) (c d : S) :
    g.comp (X + C (c + d)) = (g.comp (X + C c)).comp (X + C d) := by
  rw [comp_assoc, add_comp, X_comp, C_comp, C_add]
  congr 1
  ring

theorem tauGauss_rootGaussValue_comp {S : Type*} [CommRing S] (v : RealValuation S) (c d : S)
    (R : ℝ) (g : S[X]) :
    rootGaussValue v c R (g.comp (X + C d)) = rootGaussValue v (c + d) R g := by
  unfold rootGaussValue
  rw [add_comm c d, TauGauss.comp_add g d c]

private theorem TauGauss.natCast_nonneg {S : Type*} [CommRing S] (v : RealValuation S) (n : ℕ) :
    (0 : WithTop ℝ) ≤ v (n : S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact AddValuation.map_le_add v ih (by rw [AddValuation.map_one])

private theorem TauGauss.nsmul_le (x y : WithTop ℝ) (h : x ≤ y) (n : ℕ) : n • x ≤ n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact add_le_add ih h

private theorem TauGauss.le_coeff_comp {S : Type*} [CommRing S] (v : RealValuation S) (δ : S)
    (R : ℝ) (hδ : ((R : ℝ) : WithTop ℝ) ≤ v δ) (h : S[X]) (a : ℝ)
    (H : ∀ j : ℕ, ((a - (j : ℝ) * R : ℝ) : WithTop ℝ) ≤ v (h.coeff j)) (i : ℕ) :
    ((a - (i : ℝ) * R : ℝ) : WithTop ℝ) ≤ v ((h.comp (X + C δ)).coeff i) := by
  rw [← taylor_apply, taylor_coeff, eval_eq_sum, Polynomial.sum_def]
  apply AddValuation.map_le_sum
  intro n _
  rw [hasseDeriv_coeff, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow]
  have h1 := TauGauss.natCast_nonneg v ((n + i).choose i)
  have h2 := H (n + i)
  have h3 : (((n : ℝ) * R : ℝ) : WithTop ℝ) ≤ n • v δ := by
    have h4 := TauGauss.nsmul_le _ _ hδ n
    rwa [← WithTop.coe_nsmul, nsmul_eq_mul] at h4
  have e : ((a - (i : ℝ) * R : ℝ) : WithTop ℝ) =
      0 + ((a - ((n + i : ℕ) : ℝ) * R : ℝ) : WithTop ℝ) + (((n : ℝ) * R : ℝ) : WithTop ℝ) := by
    rw [zero_add, ← WithTop.coe_add]
    congr 1
    push_cast
    ring
  rw [e]
  exact add_le_add (add_le_add h1 h2) h3

theorem tauGauss_rootGaussValue_centre {S : Type*} [CommRing S] (v : RealValuation S) (c c' : S)
    (R : ℝ) (hR : 0 ≤ R) (hcc : ((R : ℝ) : WithTop ℝ) ≤ v (c' - c)) (g : S[X]) :
    rootGaussValue v c' R g = rootGaussValue v c R g := by
  apply TauGauss.eq_of_forall_coe_le_iff
  intro a
  rw [le_rootGaussValue_iff, le_rootGaussValue_iff]
  constructor
  · intro H i
    have e := TauGauss.comp_add g c' (c - c')
    rw [show c' + (c - c') = c by ring] at e
    rw [e]
    refine TauGauss.le_coeff_comp v (c - c') R ?_ _ a H i
    rw [AddValuation.map_sub_swap]
    exact hcc
  · intro H i
    have e := TauGauss.comp_add g c (c' - c)
    rw [show c + (c' - c) = c' by ring] at e
    rw [e]
    exact TauGauss.le_coeff_comp v (c' - c) R hcc _ a H i

theorem tauGauss_rootGaussValue_le_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (v : RealValuation S) (w : RealValuation T) (hvw : ∀ s, v s ≤ w (f s)) (c : S) (R : ℝ)
    (g : S[X]) : rootGaussValue v c R g ≤ rootGaussValue w (f c) R (g.map f) := by
  apply TauGauss.le_of_forall_coe_le
  intro a ha
  rw [le_rootGaussValue_iff] at ha ⊢
  intro i
  have hc : ((g.map f).comp (X + C (f c))).coeff i = f ((g.comp (X + C c)).coeff i) := by
    rw [show (X + C (f c) : T[X]) = (X + C c).map f by simp, ← Polynomial.map_comp,
      Polynomial.coeff_map]
  rw [hc]
  exact (ha i).trans (hvw _)

end LargeCharacteristic

end
