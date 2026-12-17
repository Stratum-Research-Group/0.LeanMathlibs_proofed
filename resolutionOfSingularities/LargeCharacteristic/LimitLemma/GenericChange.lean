import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.LimitLemma.BaseChange
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.LimitLemma.FirstVariableSplit
import LargeCharacteristic.LimitLemma.GenericPairing
import LargeCharacteristic.LimitLemma.FineHasse
import LargeCharacteristic.LimitLemma.TailSetting
import LargeCharacteristic.LimitLemma.LinearChange
import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries FormalInverseFunction
open scoped ENNReal NNReal

universe u

private theorem genericChange_mem_ideal_of_le_value {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {a : ℝ} {g : MvPowerSeries σ k} (h : ENNReal.ofReal a ≤ C.value g) :
    g ∈ C.ideal a := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.value_eq_iInf hφ] at h
  rw [C.mem_ideal_iff hφ]
  intro b hb
  have hw : 0 ≤ exponentWeight C.w b :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)
  have h1 := h.trans (iInf₂_le b hb)
  rcases le_total a 0 with ha | ha
  · exact ha.trans hw
  · exact (ENNReal.ofReal_le_ofReal_iff hw).1 h1

private theorem genericChange_order_eq_one {σ k : Type*} [Fintype σ] [Field k]
    {y : MvPowerSeries σ k} (h1 : y ∈ seriesMaximalIdeal σ k)
    (h2 : y ∉ seriesMaximalIdeal σ k ^ 2) : (seriesOrder y).toNat = 1 := by
  have ha : ((1 : ℕ) : ℕ∞) ≤ seriesOrder y := (le_seriesOrder_iff_mem_pow y 1).2 (by rwa [pow_one])
  have hb : ¬ ((2 : ℕ) : ℕ∞) ≤ seriesOrder y := fun h => h2 ((le_seriesOrder_iff_mem_pow y 2).1 h)
  generalize seriesOrder y = o at ha hb
  induction o using ENat.recTopCoe with
  | top => exact absurd le_top hb
  | coe N =>
    simp only [Nat.cast_le, ENat.toNat_natCast] at ha hb ⊢
    omega

private theorem genericChange_X_sub_notMem_sq {k : Type*} [Field k] {m : ℕ}
    (c : MvPowerSeries (Fin m) k) :
    (X 0 - rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) ∉
      seriesMaximalIdeal (Fin (m + 1)) k ^ 2 := by
  classical
  intro h
  have h0 := congrFun (firstVariableSplit_linearPart_eq_zero h) 0
  rw [linearPart, map_sub, coeff_X, if_pos rfl, coeff_rename_eq_zero] at h0
  · simp at h0
  · rintro ⟨x', hx'⟩
    have h1 := Finsupp.mapDomain_of_notMem_range x' (0 : Fin (m + 1))
      (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
    rw [hx'] at h1
    simp at h1

private theorem genericChange_X_sub_mem {k : Type*} [Field k] {m : ℕ}
    {c : MvPowerSeries (Fin m) k} (hc : constantCoeff c = 0) :
    (X 0 - rename Fin.succ c : MvPowerSeries (Fin (m + 1)) k) ∈
      seriesMaximalIdeal (Fin (m + 1)) k := by
  rw [mem_seriesMaximalIdeal, map_sub, constantCoeff_X, constantCoeff_rename, hc, sub_zero]

private theorem genericChange_linearPart_linear {σ k : Type*} [Fintype σ] [DecidableEq σ]
    [Field k] (v : σ → k) (t : σ) :
    linearPart (∑ l, C (v l) * X l : MvPowerSeries σ k) t = v t := by
  simp only [linearPart, map_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  simp

namespace Setting

variable {p n : ℕ}

private theorem genericChange_le_ubar (S : Setting.{u} p n) {h : S.Ser} {a : ℝ} (ha : 0 ≤ a)
    (hh : h ∈ S.Fbar a) : ENNReal.ofReal a ≤ S.ubar h := by
  rw [ENNReal.ofReal_eq_coe_nnreal ha]
  exact le_iSup₂ (f := fun (b : ℝ≥0) (_ : h ∈ S.Fbar b) => (b : ℝ≥0∞)) ⟨a, ha⟩ hh

private theorem genericChange_mem_Fbar (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i)
    {h : S.Ser} (hh : h ≠ 0) : h ∈ S.Fbar (S.ubar h).toReal := by
  obtain ⟨h', hred, hnu⟩ := S.exists_lift_nuK_eq_ubar hw hh
  have hmem : S.io h' ∈ S.centre.ideal (S.ubar h).toReal := by
    apply genericChange_mem_ideal_of_le_value
    rw [ENNReal.ofReal_toReal (S.ubar_ne_top hh)]
    exact le_of_eq hnu.symm
  have h2 := Ideal.mem_map_of_mem S.red (Ideal.mem_comap.2 hmem)
  rw [hred] at h2
  exact h2

end Setting

namespace Setting

variable {p n : ℕ}

theorem genericChange_ubar_le_weight (S : Setting.{u} p n) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (i : Fin n) : S.ubar (V.Y i) ≤ ENNReal.ofReal (V.w i) := by
  classical
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  refine iSup₂_le fun a ha => ?_
  have h1 : V.Y i ∈ V.ideal a := hV a a.2 ha
  have h2 := V.le_value h1
  rw [V.value_eq_iInf hφ] at h2
  refine h2.trans (iInf₂_le (Finsupp.single i 1) ?_) |>.trans (le_of_eq ?_)
  · rw [hφ i, coeff_X, if_pos rfl]
    exact one_ne_zero
  · rw [exponentWeight_single]

theorem genericChange_ubar_le_fine (S : Setting.{u} p n) (hw : ∀ i, 0 < S.centre.w i)
    (V : Centre (Fin n) S.k) (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ l, φ (V.Y l) = X l)
    (i : Fin n) (h : S.Ser) (s : ℕ) :
    S.ubar h ≤ S.ubar (φ.symm (hasseDeriv (Finsupp.single i s) (φ h))) +
      ENNReal.ofReal (s * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y)) ∧
      0 ≤ S.defect V.Y := by
  classical
  have hY0 : ∀ l, V.Y l ≠ 0 := fun l h0 =>
    V.isParameters.linearIndependent.ne_zero l (by rw [h0]; funext t; simp [linearPart])
  choose Xc hXred hXnu using fun l => S.exists_lift_nuK_eq_ubar hw (hY0 l)
  have hX : S.IsCoordinates Xc := by
    unfold Setting.IsCoordinates
    simpa only [hXred] using V.isParameters
  obtain ⟨φL, hφL⟩ := S.exists_algEquiv_of_isCoordinates hX
  set be : Fin n → ℝ := fun l => (S.ubar (V.Y l)).toReal with hbedef
  have hbe0 : ∀ l, 0 ≤ be l := fun l => ENNReal.toReal_nonneg
  have hbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l) := fun l => by
    rw [hXnu l, hbedef, ENNReal.ofReal_toReal (S.ubar_ne_top (hY0 l))]
  have hsum := (S.card_be_le_card_w hX be hbe0 hbe 0).2
  have hDe : 0 ≤ S.defect V.Y := by
    unfold Setting.defect
    linarith
  refine ⟨?_, hDe⟩
  have hc : 0 ≤ (s : ℝ) * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg ENNReal.toReal_nonneg (by linarith))
  have hψ' : ∀ l, φ.symm (X l) = S.red (Xc l) := fun l => by
    rw [hXred, AlgEquiv.symm_apply_eq, hφ]
  refine UbarHasse.ubar_le_ubar_add_of_mem S hc fun a hac ha => ?_
  obtain ⟨g, hg, rfl⟩ := UbarHasse.exists_lift_mem_of_mem_Fbar S ha
  have hv := S.nuK_le_nuK_hasseDeriv_single hX φL hφL be hbe0 hbe i s g
  have hga : (a : ℝ≥0∞) ≤ S.nuK g := S.centre.le_value hg
  have hb : (0 : ℝ) ≤ a - s * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y) := by linarith
  have hdef : S.defect V.Y = ∑ l, S.centre.w l - ∑ l, be l := rfl
  have hle : ENNReal.ofReal ((a : ℝ) - s * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y)) ≤
      S.nuK (φL (hasseDerivRing (Finsupp.single i s) (φL.symm g))) := by
    refine ENNReal.le_of_add_le_add_right
      (a := ENNReal.ofReal (s * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y)))
      ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add hb hc, sub_add_cancel, ENNReal.ofReal_coe_nnreal]
    refine hga.trans (hv.trans (le_of_eq ?_))
    rw [hdef]
  have hmem : φL (hasseDerivRing (Finsupp.single i s) (φL.symm g)) ∈
      S.idealL ((a : ℝ) - s * ((S.ubar (V.Y i)).toReal + 2 * S.defect V.Y)) :=
    CentreLeibniz.mem_ideal_of_le_value S.centre hle
  have hred := S.red_hasseDeriv φL hφL φ.symm hψ' (Finsupp.single i s) g
  rw [AlgEquiv.symm_symm] at hred
  rw [← hred]
  exact Ideal.mem_map_of_mem _ hmem

theorem genericChange_dominates_cap (S : Setting.{u} p n) {V : Centre (Fin n) S.k}
    (hV : S.Dominates V) (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ l, φ (V.Y l) = X l) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hder : ∀ i (h : S.Ser) (s : ℕ), S.ubar h ≤
      S.ubar (φ.symm (hasseDeriv (Finsupp.single i s) (φ h))) + ENNReal.ofReal (s * r i))
    (V' : Centre (Fin n) S.k) (hY : V'.Y = V.Y) (hw' : V'.w = fun i => min (V.w i) (r i)) :
    S.Dominates V' := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ W : Centre (Fin n) S.k, W.Y = V.Y →
      W.w = (fun i => if i ∈ s then min (V.w i) (r i) else V.w i) → S.Dominates W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hWY hWw
      have hWV : W = V := by
        cases W
        cases V
        simp only at hWY hWw
        subst hWY
        simp only [Finset.notMem_empty, if_false] at hWw
        subst hWw
        rfl
      rw [hWV]
      exact hV
    | insert i s hi ih =>
      intro W hWY hWw
      let Ws : Centre (Fin n) S.k :=
        ⟨V.Y, fun t => if t ∈ s then min (V.w t) (r t) else V.w t, V.isParameters,
          fun t => by
            split_ifs
            · exact le_min (V.nonneg t) (hr t)
            · exact V.nonneg t⟩
      have hWs : S.Dominates Ws := ih Ws rfl rfl
      refine S.dominates_update_min hWs φ hφ i (r i) (hr i) (hder i) W hWY ?_
      rw [hWw]
      funext t
      by_cases ht : t = i
      · subst ht
        simp [Ws, hi]
      · simp [Ws, ht]
  exact key Finset.univ V' hY (by rw [hw']; funext i; simp)

end Setting

theorem genericChange_psi_mono {N : ℕ} (g : Gauge N) {σ : Type*} [Fintype σ]
    {b w : σ → ℝ} (h : ∀ s, b s ≤ w s) : g.psi b ≤ g.psi w := by
  unfold Gauge.psi
  refine ciSup_mono (Set.finite_range _).bddAbove fun ι => ?_
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (g.pos _).le

private theorem genericChange_pIndep_comp {p : ℕ} [Fact p.Prime] {R ι ι' : Type*} [CommRing R]
    {f : ι → ι'} (hf : Function.Injective f) {b : ι' → R} (h : IsPIndependent p b) :
    IsPIndependent p (b ∘ f) := by
  classical
  intro a hr h0
  have hinj : Function.Injective (Finsupp.mapDomain f : (ι →₀ ℕ) → (ι' →₀ ℕ)) :=
    Finsupp.mapDomain_injective hf
  have h1 := h (a.mapDomain (Finsupp.mapDomain f)) ?_ (by
    rw [PBasis.combination_mapDomain hf]
    exact h0)
  · exact Finsupp.mapDomain_injective hinj (h1.trans Finsupp.mapDomain_zero.symm)
  · intro μ hμ i'
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hμ)
    by_cases hi : i' ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hi
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact hr ν hν i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
      exact (Fact.out : p.Prime).pos

private theorem genericChange_isPSeparable_fractionRing {p : ℕ} [Fact p.Prime] (k : Type*)
    [Field k] [CharP k p] (τ : Type*) :
    IsPSeparable p (algebraMap k (FractionRing (MvPolynomial τ k))) := by
  obtain ⟨B, hB⟩ := PBasis.exists_isPBasis (p := p) k
  rw [isPSeparable_iff_exists_isPBasis]
  refine ⟨B, hB, ?_⟩
  have h := genericChange_pIndep_comp Sum.inl_injective
    (PBasis.isPBasis_fractionRing_mvPolynomial hB τ).isPIndependent
  have hfun : (fun x : B => algebraMap k (FractionRing (MvPolynomial τ k)) x) =
      (fun i => algebraMap (MvPolynomial τ k) (FractionRing (MvPolynomial τ k))
        (Sum.elim (fun i : B => MvPolynomial.C (i : k)) MvPolynomial.X i)) ∘ Sum.inl := by
    funext x
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial τ k) (FractionRing (MvPolynomial τ k)),
      MvPolynomial.algebraMap_eq]
  rw [hfun]
  exact h

namespace Setting

variable {p n : ℕ}

structure GenericChangeData (S₀ S : Setting.{u} p n) extends S₀.BaseChangeData S where

  gg : Matrix (Fin n) (Fin n) S.k
  gg_det : IsUnit gg.det
  gg_indep : @AlgebraicIndependent (Fin n × Fin n) S₀.k S.k (fun ij => gg ij.1 ij.2) _ _
    j.toAlgebra
  isSeparable : ∀ x : S.k,
    IsSeparable (Subfield.closure (Set.range j ∪ Set.range fun ij : Fin n × Fin n => gg ij.1 ij.2)) x
  φ_X : ∀ i, φ (X i) = ∑ l, C (gg⁻¹ i l) * X l

  ι : S₀.K' →+* S.K'
  ι_algebraMap : ∀ a : PowerSeries S₀.k,
    ι (algebraMap _ _ a) = algebraMap _ _ (PowerSeries.map j a)
  finrank_eq : Module.finrank (LaurentSeries S.k) S.K' = Module.finrank (LaurentSeries S₀.k) S₀.K'
  xi_eq : ∀ i, S.xi i = ∑ l, algebraMap (PowerSeries S.k) S.K' (PowerSeries.C (gg i l)) * ι (S₀.xi l)
  centre_eq : ∃ (ψ : S.BB ≃ₐ[S.K'] S.BB) (C' : Centre (Fin n) S.K'),
    (∀ l, ψ (X l) = ∑ m, C (algebraMap (PowerSeries S.k) S.K' (PowerSeries.C (gg⁻¹ l m))) * X m) ∧
    (∀ i, C'.Y i = ψ (MvPowerSeries.map ι (S₀.centre.Y (perm i)))) ∧ C'.w = S.centre.w ∧
    S.centre.Equiv C'

end Setting

private theorem genericChange_inv_map {K L : Type*} [Field K] [Field L] (A : K →+* L) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : (M.map A)⁻¹ = M⁻¹.map A := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul M hM, Matrix.map_one _ (map_zero A) (map_one A)]

private theorem genericChange_indep_K' {p n : ℕ} {S₀ S : Setting.{u} p n}
    (D : S₀.GenericChangeData S) :
    letI := D.ι.toAlgebra
    AlgebraicIndependent S₀.K' (fun ij : Fin n × Fin n =>
      algebraMap (PowerSeries S.k) S.K' (PowerSeries.C (D.gg ij.1 ij.2))) := by
  classical
  let _ : Algebra (PowerSeries S₀.k) (PowerSeries S.k) := (PowerSeries.map D.j).toAlgebra
  let _ : Algebra (PowerSeries S₀.k) S.K' :=
    ((algebraMap (PowerSeries S.k) S.K').comp (PowerSeries.map D.j)).toAlgebra
  have h1 := genericPairing_powerSeries_algebraicIndependent D.j D.gg_indep
  have hinj : Function.Injective (algebraMap (PowerSeries S.k) S.K') := by
    rw [IsScalarTower.algebraMap_eq (PowerSeries S.k) (LaurentSeries S.k) S.K']
    exact (algebraMap (LaurentSeries S.k) S.K').injective.comp
      (IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k))
  let f : PowerSeries S.k →ₐ[PowerSeries S₀.k] S.K' :=
    { algebraMap (PowerSeries S.k) S.K' with commutes' := fun _ => rfl }
  have h2 := h1.map' (f := f) hinj
  let _ : Algebra (LaurentSeries S₀.k) S.K' :=
    (D.ι.comp (algebraMap (LaurentSeries S₀.k) S₀.K')).toAlgebra
  have ht1 : IsScalarTower (PowerSeries S₀.k) (LaurentSeries S₀.k) S.K' := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change algebraMap (PowerSeries S.k) S.K' (PowerSeries.map D.j r) =
      D.ι (algebraMap (LaurentSeries S₀.k) S₀.K' (algebraMap (PowerSeries S₀.k) (LaurentSeries S₀.k) r))
    rw [← IsScalarTower.algebraMap_apply, D.ι_algebraMap]
  have hal : Algebra.IsAlgebraic (PowerSeries S₀.k) (LaurentSeries S₀.k) :=
    IsLocalization.isAlgebraic (LaurentSeries S₀.k) (nonZeroDivisors (PowerSeries S₀.k))
  have h3 := h2.extendScalars (LaurentSeries S₀.k)
  let _ := D.ι.toAlgebra
  have ht2 : IsScalarTower (LaurentSeries S₀.k) S₀.K' S.K' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h3.extendScalars S₀.K'

theorem exists_genericChangeData {p n : ℕ} [Fact p.Prime] (S₀ : Setting.{u} p n)
    (hw : ∀ i, 0 < S₀.centre.w i) (e : Fin n ≃ Fin n) :
    ∃ (S : Setting.{u} p n) (D : S₀.GenericChangeData S), D.perm = e := by
  classical
  set K := FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) with hKdef
  set k' := SeparableClosure K with hk'def
  set j' : S₀.k →+* k' := (algebraMap K k').comp (algebraMap S₀.k K) with hj'def
  have hj' : IsPSeparable p j' :=
    (genericChange_isPSeparable_fractionRing S₀.k (Fin n × Fin n)).comp
      (isPSeparable_algebraMap_separableClosure K)
  set g' : Fin n × Fin n → k' := fun ij =>
    algebraMap K k' (algebraMap (MvPolynomial (Fin n × Fin n) S₀.k) K (MvPolynomial.X ij))
    with hg'def
  have hind' : letI := j'.toAlgebra; AlgebraicIndependent S₀.k g' := by
    let _ := j'.toAlgebra
    rw [algebraicIndependent_iff_injective_aeval]
    have hext : (MvPolynomial.aeval g' : MvPolynomial (Fin n × Fin n) S₀.k →ₐ[S₀.k] k').toRingHom =
        (algebraMap K k').comp (algebraMap (MvPolynomial (Fin n × Fin n) S₀.k) K) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
          RingHom.comp_apply]
        change j' r = _
        rw [hj'def, RingHom.comp_apply]
        congr 1
      · intro ij
        simp [hg'def]
    intro a b hab
    have h1 : (MvPolynomial.aeval g' : MvPolynomial (Fin n × Fin n) S₀.k →ₐ[S₀.k] k').toRingHom a =
        (MvPolynomial.aeval g' : MvPolynomial (Fin n × Fin n) S₀.k →ₐ[S₀.k] k').toRingHom b := hab
    rw [hext] at h1
    exact IsFractionRing.injective _ K ((algebraMap K k').injective h1)
  obtain ⟨S₁, ek, ι, D₁, hDj, hDφ, -, hι, hfin, -, hxi, hY, hw₁⟩ :=
    S₀.exists_sepBaseChange hw k' j' hj'
  set j : S₀.k →+* S₁.k := ek.toRingHom.comp j' with hjdef
  set gg : Matrix (Fin n) (Fin n) S₁.k := fun i l => ek (g' (i, l)) with hggdef
  have hind : letI := j.toAlgebra; AlgebraicIndependent S₀.k (fun ij : Fin n × Fin n =>
      gg ij.1 ij.2) := by
    let _ := j'.toAlgebra
    let _ := j.toAlgebra
    let f : k' →ₐ[S₀.k] S₁.k := { ek.toRingHom with commutes' := fun _ => rfl }
    exact hind'.map' (f := f) ek.injective
  have hdet : IsUnit gg.det := by
    let _ := j.toAlgebra
    exact isUnit_iff_ne_zero.2 (genericPairing_det_g_ne_zero gg hind)
  set Fs : Subfield S₁.k := Subfield.closure
    (Set.range j ∪ Set.range fun ij : Fin n × Fin n => gg ij.1 ij.2) with hFs
  have hΨ : (ek.toRingHom.comp (algebraMap K k')).comp
      (algebraMap (MvPolynomial (Fin n × Fin n) S₀.k) K) =
        MvPolynomial.eval₂Hom j (fun ij => gg ij.1 ij.2) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, RingHom.comp_apply, hjdef,
        RingHom.comp_apply, hj'def, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply S₀.k (MvPolynomial (Fin n × Fin n) S₀.k) K r]
    · intro ij
      simp [hggdef, hg'def]
  have hmemF : ∀ z : K, ek (algebraMap K k' z) ∈ Fs := by
    intro z
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n × Fin n) S₀.k) z
    have hab : ∀ c : MvPolynomial (Fin n × Fin n) S₀.k,
        ek (algebraMap K k' (algebraMap (MvPolynomial (Fin n × Fin n) S₀.k) K c)) ∈ Fs := by
      intro c
      have h2 : ek (algebraMap K k' (algebraMap (MvPolynomial (Fin n × Fin n) S₀.k) K c)) =
          MvPolynomial.eval₂ j (fun ij => gg ij.1 ij.2) c :=
        congrArg (fun F => F c) hΨ
      rw [h2]
      refine MvPolynomial.eval₂_mem (s := Fs)
        (fun i _ => Subfield.subset_closure (Or.inl ⟨MvPolynomial.coeff i c, rfl⟩))
        (fun ij => Subfield.subset_closure (Or.inr ⟨ij, rfl⟩))
    rw [map_div₀, map_div₀]
    exact Subfield.div_mem _ (hab a) (hab b)
  let ρ : K →+* ↥Fs :=
    { toFun := fun z => ⟨ek (algebraMap K k' z), hmemF z⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hsep : ∀ x : S₁.k, IsSeparable Fs x := by
    intro x
    obtain ⟨y, rfl⟩ := ek.surjective x
    have hy : (minpoly K y).Separable := Algebra.IsSeparable.isSeparable K y
    have hP : Polynomial.aeval (ek y) ((minpoly K y).map ρ) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hc : (algebraMap Fs S₁.k).comp ρ = ek.toRingHom.comp (algebraMap K k') := by
        ext z
        rfl
      rw [hc]
      change Polynomial.eval₂ (ek.toRingHom.comp (algebraMap K k')) (ek.toRingHom y) _ = 0
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    exact (Polynomial.Separable.map (f := ρ) hy).of_dvd (minpoly.dvd Fs (ek y) hP)
  have hFbar : ∀ a, (S₁.linearChange hdet e).Fbar a = Ideal.map (linearChangeEquiv gg⁻¹
      (Matrix.isUnit_nonsing_inv_det gg hdet) : S₁.Ser ≃ₐ[S₁.k] S₁.Ser)
        (Ideal.map (MvPowerSeries.map j) (S₀.Fbar a)) := by
    intro a
    rw [S₁.linearChange_Fbar hdet e a, D₁.Fbar_eq a, hDφ, hDj]
    congr 1
    ext y
    rw [Ideal.mem_map_iff_of_surjective _ (AlgEquiv.refl : S₁.Ser ≃ₐ[S₁.k] S₁.Ser).surjective]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨y, hy, rfl⟩
  refine ⟨S₁.linearChange hdet e, ⟨⟨j, linearChangeEquiv gg⁻¹ (Matrix.isUnit_nonsing_inv_det gg hdet), e,
    hDj ▸ D₁.isPSeparable, ?_, hFbar⟩, gg, hdet, hind, hsep, ?_, ι, hι, hfin, ?_, ?_⟩, rfl⟩
  · show (fun i => S₁.centre.w (e i)) = S₀.centre.w ∘ e
    rw [hw₁]
    rfl
  · intro i
    exact linearChangeEquiv_X gg⁻¹ (Matrix.isUnit_nonsing_inv_det gg hdet) i
  · intro i
    show S₁.linearChangeXi gg i = _
    rw [Setting.linearChangeXi, hxi]
    rfl
  · refine ⟨S₁.linearChangeB hdet, (S₁.linearChange hdet e).centre, fun l => S₁.linearChangeB_X hdet l, fun i => ?_, rfl,
      Centre.Equiv.refl _⟩
    show S₁.linearChangeB hdet (S₁.centre.Y (e i)) = _
    rw [hY]
    rfl

theorem exists_split_of_genericChangeData {p n : ℕ} [Fact p.Prime] {S₀ S : Setting.{u} p (n + 2)}
    (D : S₀.GenericChangeData S) (hw : ∀ i, 0 < S₀.centre.w i)
    (h0 : S.centre.w 0 = S.maxWeight) :
    ∃ (ctilde : MvPowerSeries (Fin (n + 1)) S.K') (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K'),
      constantCoeff ctilde = S.xi 0 ∧ IsParameters a ∧ ∃ C' : Centre (Fin (n + 2)) S.K',
        C'.Y = Fin.cons (C (S.xi 0) + X 0 - tailEmb S.K' (n + 1) ctilde)
          (fun i => tailEmb S.K' (n + 1) (a i)) ∧ C'.w = S.centre.w ∧ S.centre.Equiv C' := by
  classical
  obtain ⟨ψ, C', hψX, hC'Y, hC'w, hEq⟩ := D.centre_eq
  set A : S.k →+* S.K' := (algebraMap (PowerSeries S.k) S.K').comp PowerSeries.C with hA
  set Y0 := S₀.centre.Y (D.perm 0) with hY0
  set ℓ : Fin (n + 2) → S₀.K' := linearPart Y0 with hℓdef
  have hℓ : ℓ ≠ 0 := S₀.centre.isParameters.linearIndependent.ne_zero (D.perm 0)
  have hmapm : MvPowerSeries.map D.ι Y0 ∈ seriesMaximalIdeal (Fin (n + 2)) S.K' := by
    rw [mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_map,
      mem_seriesMaximalIdeal.1 (S₀.centre.isParameters.mem_maximalIdeal _), map_zero]
  have hF0 : constantCoeff (C'.Y 0) = 0 :=
    mem_seriesMaximalIdeal.1 (C'.isParameters.mem_maximalIdeal 0)
  have hF1 : coeff (Finsupp.single 0 1) (C'.Y 0) ≠ 0 := by
    change linearPart (C'.Y 0) 0 ≠ 0
    rw [hC'Y 0, firstVariableSplit_linearPart_algEquiv ψ hmapm 0]
    have hl : ∀ i, linearPart (ψ (X i)) 0 = (D.gg.map A)⁻¹ i 0 := fun i => by
      rw [hψX i, genericChange_linearPart_linear, genericChange_inv_map A D.gg D.gg_det]
      rfl
    have hm : ∀ i, linearPart (MvPowerSeries.map D.ι Y0) i = D.ι (ℓ i) := fun i => by
      simp [linearPart, ℓ, MvPowerSeries.coeff_map]
    simp only [hl, hm]
    let _ := D.ι.toAlgebra
    exact genericPairing_ne_zero (D.gg.map A) (genericChange_indep_K' D) ℓ hℓ 0
  obtain ⟨c, u, hc0, hu, hFu⟩ := firstVariableSplit_exists (C'.Y 0) hF0 hF1
  choose a q hdec using fun i : Fin (n + 1) => firstVariableSplit_decomp hc0 (C'.Y i.succ)
  set Y'' : Fin (n + 2) → S.BB :=
    Fin.cons (X 0 - rename Fin.succ c) (fun i => rename Fin.succ (a i)) with hY''def
  have hY''0 : Y'' 0 = (↑(hu.unit⁻¹) : S.BB) * C'.Y 0 := by
    rw [hY''def, Fin.cons_zero, hFu, ← mul_assoc, hu.val_inv_mul, one_mul]
  have hY''s : ∀ i, Y'' i.succ = C'.Y i.succ - Y'' 0 * q i := fun i => by
    have h1 := hdec i
    rw [hY''def, Fin.cons_succ, Fin.cons_zero]
    rw [h1]
    ring
  have hpar : IsParameters Y'' := firstVariableSplit_isParameters_of_triangular C'.isParameters
    (hu.unit⁻¹).isUnit hY''0 q hY''s
  have ha : IsParameters a := firstVariableSplit_isParameters_tail (c := c) hpar
  have hR : ∀ s, C'.w s ≤ C'.w 0 := fun s => by
    rw [hC'w, h0]
    exact le_ciSup (Finite.bddAbove_range _) s
  have h0mem : Y'' 0 ∈ C'.ideal (C'.w 0) := by
    rw [hY''0]
    exact Ideal.mul_mem_left _ _ (C'.Y_mem_ideal 0)
  have hmem : ∀ s, Y'' s ∈ C'.ideal (C'.w s) := by
    intro s
    refine Fin.cases h0mem (fun i => ?_) s
    rw [hY''s]
    exact Ideal.sub_mem _ (C'.Y_mem_ideal _)
      (Ideal.mul_mem_right _ _ (C'.ideal_antitone (hR _) h0mem))
  have hE := C'.equiv_of_mem_ideal hpar hmem
  refine ⟨C (S.xi 0) + c, a, by simp [hc0], ha, ⟨Y'', C'.w, hpar, C'.nonneg⟩, ?_, hC'w,
    hEq.trans hE.symm⟩
  have h1 : (tailEmb S.K' (n + 1)) (C (S.xi 0) + c) = C (S.xi 0) + rename Fin.succ c := by
    simp [tailEmb, rename_C]
  show Y'' = _
  funext s
  refine Fin.cases ?_ (fun i => ?_) s
  · rw [hY''def, Fin.cons_zero, Fin.cons_zero, h1]
    ring
  · rw [hY''def, Fin.cons_succ, Fin.cons_succ]
    rfl

theorem exists_max_ubar_of_genericChangeData {p n : ℕ} [Fact p.Prime]
    {S₀ S : Setting.{u} p (n + 2)} (D : S₀.GenericChangeData S) (hw : ∀ i, 0 < S₀.centre.w i) :
    ∃ (be1 : ℝ) (cu : MvPowerSeries (Fin (n + 1)) S.k), 0 ≤ be1 ∧ be1 ≤ S.maxWeight ∧
      constantCoeff cu = 0 ∧ S.ubar (X 0 - S.embA cu) = ENNReal.ofReal be1 ∧
      ∀ y : S.Ser, y ∈ seriesMaximalIdeal (Fin (n + 2)) S.k →
        y ∉ seriesMaximalIdeal (Fin (n + 2)) S.k ^ 2 → S.ubar y ≤ ENNReal.ofReal be1 := by
  classical
  have hwS : ∀ i, 0 < S.centre.w i := Setting.BaseChange.weights_pos ⟨D.toBaseChangeData⟩ hw
  set M := seriesMaximalIdeal (Fin (n + 2)) S.k with hMdef
  set P : Set S.Ser := {y | y ∈ M ∧ y ∉ M ^ 2} with hPdef
  have hR0 : 0 ≤ S.maxWeight :=
    (S.centre.nonneg 0).trans (le_ciSup (Finite.bddAbove_range _) 0)
  have hne0 : ∀ y ∈ P, y ≠ 0 := fun y hy h0 => hy.2 (h0 ▸ Ideal.zero_mem _)
  have hbound : ∀ y ∈ P, S.ubar y ≤ ENNReal.ofReal S.maxWeight := fun y hy => by
    have h := S.ubar_le_maxWeight_mul_order (hne0 y hy)
    rwa [genericChange_order_eq_one hy.1 hy.2, Nat.cast_one, mul_one] at h
  have hfin : (S.ubar '' P).Finite := by
    refine (S.finite_nuK_values_le hwS S.maxWeight).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h', -, hnu⟩ := S.exists_lift_nuK_eq_ubar hwS (hne0 y hy)
    exact ⟨⟨h', hnu⟩, hbound y hy⟩
  have hX0P : (X 0 : S.Ser) ∈ P := by
    refine ⟨X_mem_seriesMaximalIdeal 0, fun h => ?_⟩
    have h0 := congrFun (firstVariableSplit_linearPart_eq_zero h) 0
    simp [linearPart_X] at h0
  obtain ⟨t, ⟨y₀, hy₀, rfl⟩, htmax⟩ :=
    Set.exists_max_image (S.ubar '' P) id hfin ⟨_, ⟨_, hX0P, rfl⟩⟩
  have hne_top : S.ubar y₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound y₀ hy₀)
  set be1 := (S.ubar y₀).toReal with hbe1def
  have hofReal : S.ubar y₀ = ENNReal.ofReal be1 := (ENNReal.ofReal_toReal hne_top).symm
  have hmax : ∀ y : S.Ser, y ∈ M → y ∉ M ^ 2 → S.ubar y ≤ ENNReal.ofReal be1 := by
    intro y h1 h2
    rw [← hofReal]
    exact htmax _ ⟨y, ⟨h1, h2⟩, rfl⟩
  have hbe0 : 0 ≤ be1 := ENNReal.toReal_nonneg
  have hbeR : be1 ≤ S.maxWeight := ENNReal.toReal_le_of_le_ofReal hR0 (hbound y₀ hy₀)
  rcases eq_or_lt_of_le hbe0 with h0 | hpos
  · refine ⟨be1, 0, hbe0, hbeR, map_zero _, ?_, hmax⟩
    rw [map_zero, sub_zero]
    refine le_antisymm (hmax _ hX0P.1 hX0P.2) ?_
    rw [← h0, ENNReal.ofReal_zero]
    exact zero_le
  have hy₀F : y₀ ∈ S.Fbar be1 := Setting.genericChange_mem_Fbar S hwS (hne0 y₀ hy₀)
  have hFm : ∀ z ∈ S.Fbar be1, z ∈ M := by
    intro z hz
    by_contra hzM
    have hu : IsUnit z := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact fun h => hzM (mem_seriesMaximalIdeal.2 h)
    have h1 : (1 : S.Ser) ∈ S.Fbar be1 := by
      rw [Ideal.eq_top_of_isUnit_mem _ hz hu]
      exact Submodule.mem_top
    have h2 := Setting.genericChange_le_ubar S hbe0 h1
    have h3 := S.ubar_le_maxWeight_mul_order (one_ne_zero : (1 : S.Ser) ≠ 0)
    have h4 : seriesOrder (1 : S.Ser) = 0 :=
      nonpos_iff_eq_zero.1 (by simpa using MvPowerSeries.order_le (f := (1 : S.Ser)) (d := 0) (by simp))
    rw [h4, ENat.toNat_zero, Nat.cast_zero, mul_zero, ENNReal.ofReal_zero] at h3
    have h5 := h2.trans h3
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h5
    linarith
  have hmapM : ∀ f : S₀.Ser, f ∈ seriesMaximalIdeal (Fin (n + 2)) S₀.k →
      MvPowerSeries.map D.j f ∈ M := by
    intro f hf
    rw [mem_seriesMaximalIdeal] at hf ⊢
    rw [MvPowerSeries.constantCoeff_map, hf, map_zero]
  have hex : ∃ f ∈ S₀.Fbar be1, f ∈ seriesMaximalIdeal (Fin (n + 2)) S₀.k ∧ linearPart f ≠ 0 := by
    by_contra hcon
    have hsub : ∀ f ∈ S₀.Fbar be1, MvPowerSeries.map D.j f ∈ M ^ 2 := by
      intro f hf
      have hfm : f ∈ seriesMaximalIdeal (Fin (n + 2)) S₀.k := by
        by_contra hfm
        have hu : IsUnit f := by
          rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
          exact fun h => hfm (mem_seriesMaximalIdeal.2 h)
        have himg : D.φ (MvPowerSeries.map D.j f) ∈ S.Fbar be1 := by
          rw [D.Fbar_eq]
          exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hf)
        have hM := hFm _ himg
        rw [mem_seriesMaximalIdeal] at hM
        have hu' : IsUnit (D.φ (MvPowerSeries.map D.j f)) := (hu.map _).map _
        rw [MvPowerSeries.isUnit_iff_constantCoeff, hM] at hu'
        exact not_isUnit_zero hu'
      have hf2 : f ∈ seriesMaximalIdeal (Fin (n + 2)) S₀.k ^ 2 :=
        mem_sq_of_linearPart_eq_zero hfm (by
          by_contra hl
          exact hcon ⟨f, hf, hfm, hl⟩)
      have hle : Ideal.map (MvPowerSeries.map D.j) (seriesMaximalIdeal (Fin (n + 2)) S₀.k ^ 2) ≤
          M ^ 2 := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (hmapM x hx)) 2
      exact hle (Ideal.mem_map_of_mem _ hf2)
    have hsub2 : S.Fbar be1 ≤ M ^ 2 := by
      rw [D.Fbar_eq, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro f hf
      exact algEquiv_mem_pow D.φ (hsub f hf)
    exact hy₀.2 (hsub2 hy₀F)
  obtain ⟨f, hfJ, hfM, hfl⟩ := hex
  set y := D.φ (MvPowerSeries.map D.j f) with hydef
  have hyF : y ∈ S.Fbar be1 := by
    rw [D.Fbar_eq]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hfJ)
  have hyM : y ∈ M := hFm y hyF
  have hcoef : coeff (Finsupp.single 0 1) y ≠ 0 := by
    change linearPart y 0 ≠ 0
    rw [hydef, firstVariableSplit_linearPart_algEquiv D.φ (hmapM f hfM) 0]
    have hl : ∀ i, linearPart (D.φ (X i)) 0 = D.gg⁻¹ i 0 := fun i => by
      rw [D.φ_X i, genericChange_linearPart_linear]
    have hm : ∀ i, linearPart (MvPowerSeries.map D.j f) i = D.j (linearPart f i) := fun i => by
      simp [linearPart, MvPowerSeries.coeff_map]
    simp only [hl, hm]
    let _ := D.j.toAlgebra
    exact genericPairing_ne_zero D.gg D.gg_indep (linearPart f) hfl 0
  obtain ⟨cu, u, hcu0, hu, hyu⟩ := firstVariableSplit_exists y (mem_seriesMaximalIdeal.1 hyM) hcoef
  have hxF : X 0 - S.embA cu ∈ S.Fbar be1 := by
    have he : X 0 - S.embA cu = (↑(hu.unit⁻¹) : S.Ser) * y := by
      rw [hyu, ← mul_assoc, hu.val_inv_mul, one_mul]
      rfl
    rw [he]
    exact Ideal.mul_mem_left _ _ hyF
  refine ⟨be1, cu, hbe0, hbeR, hcu0, le_antisymm ?_ (Setting.genericChange_le_ubar S hbe0 hxF), hmax⟩
  exact hmax _ (genericChange_X_sub_mem hcu0) (genericChange_X_sub_notMem_sq cu)

theorem nonempty_projectedData_of_split {p n : ℕ} [Fact p.Prime] (g : Gauge (n + 2))
    (hG : ConditionG (n + 2) g.c p) {S : Setting.{u} p (n + 2)} (hw : ∀ i, 0 < S.centre.w i)
    (h0 : S.centre.w 0 = S.maxWeight) (ctilde : MvPowerSeries (Fin (n + 1)) S.K')
    (hct : constantCoeff ctilde = S.xi 0) (a : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) S.K')
    (ha : IsParameters a)
    (hC : ∃ C' : Centre (Fin (n + 2)) S.K',
      C'.Y = Fin.cons (C (S.xi 0) + X 0 - tailEmb S.K' (n + 1) ctilde)
        (fun i => tailEmb S.K' (n + 1) (a i)) ∧ C'.w = S.centre.w ∧ S.centre.Equiv C')
    (be1 : ℝ) (cu : MvPowerSeries (Fin (n + 1)) S.k) (hbe1 : 0 ≤ be1) (hbe1R : be1 ≤ S.maxWeight)
    (hcu : constantCoeff cu = 0) (hucu : S.ubar (X 0 - S.embA cu) = ENNReal.ofReal be1)
    (hmax : ∀ y : S.Ser, y ∈ seriesMaximalIdeal (Fin (n + 2)) S.k →
      y ∉ seriesMaximalIdeal (Fin (n + 2)) S.k ^ 2 → S.ubar y ≤ ENNReal.ofReal be1)
    (ih : LimitConclusion (tailGauge g) (S.tailSetting a ha)) :
    Nonempty (ProjectedData g S) := by
  classical
  set T := S.tailSetting a ha with hTdef
  have hwT : ∀ i, 0 < T.centre.w i := fun i => hw i.succ
  obtain ⟨V, hVdom, hVmax, hVpsi⟩ := ih
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  have hfine := fun i h s => T.genericChange_ubar_le_fine hwT V φ hφ i h s
  have hDe : 0 ≤ T.defect V.Y := (hfine 0 0 0).2
  set r : Fin (n + 1) → ℝ := fun i => (T.ubar (V.Y i)).toReal + 2 * T.defect V.Y with hrdef
  have hr : ∀ i, 0 ≤ r i := fun i => add_nonneg ENNReal.toReal_nonneg (by linarith)
  set b : Fin (n + 1) → ℝ := fun i => min (V.w i) (r i) with hbdef
  let Vb : Centre (Fin (n + 1)) T.k :=
    ⟨V.Y, b, V.isParameters, fun i => le_min (V.nonneg i) (hr i)⟩
  have hdomb : T.Dominates Vb :=
    T.genericChange_dominates_cap hVdom φ hφ r hr (fun i h s => (hfine i h s).1) Vb rfl rfl
  have hbpos : ∀ i, 0 < b i := fun i => Setting.Dominates.pos (S := T) hwT hdomb i
  have hTS : T.maxWeight ≤ S.maxWeight :=
    ciSup_le fun i => le_ciSup (Finite.bddAbove_range _) i.succ
  have hble : ∀ i, b i ≤ S.maxWeight := fun i =>
    (min_le_left _ _).trans ((hVmax i).trans hTS)
  have hbeb : ∀ i, (T.ubar (V.Y i)).toReal ≤ b i := fun i =>
    ENNReal.toReal_le_of_le_ofReal (hbpos i).le (T.genericChange_ubar_le_weight hdomb i)
  have hbe1' : ∀ i, (T.ubar (V.Y i)).toReal ≤ be1 := fun i => by
    have h1 := S.ubar_tailSetting_le ctilde a ha hC (V.Y i)
    have hm : S.embA (V.Y i) ∈ seriesMaximalIdeal (Fin (n + 2)) S.k := by
      rw [mem_seriesMaximalIdeal]
      have := V.isParameters.mem_maximalIdeal i
      rw [mem_seriesMaximalIdeal] at this
      simp [Setting.embA, tailEmb, constantCoeff_rename, this]
    have hm2 : S.embA (V.Y i) ∉ seriesMaximalIdeal (Fin (n + 2)) S.k ^ 2 := by
      intro h2
      have h3 := congrFun (firstVariableSplit_linearPart_eq_zero h2)
      have hl := V.isParameters.linearIndependent.ne_zero i
      apply hl
      funext t
      have h4 := h3 t.succ
      rw [linearPart] at h4 ⊢
      have h5 := coeff_embDomain_rename (R := S.k) (Fin.succEmb (n + 1)) (V.Y i)
        (Finsupp.single t 1)
      simp only [Fin.coe_succEmb, Finsupp.embDomain_single] at h5
      simp only [Setting.embA, tailEmb] at h4
      rw [h5] at h4
      simpa using h4
    exact ENNReal.toReal_le_of_le_ofReal hbe1 (h1.trans (hmax _ hm hm2))
  refine ⟨⟨h0, ctilde, hct, a, ha, hC, be1, hbe1, hbe1R, cu, hcu, hucu, hmax, V.Y,
    V.isParameters, b, hbpos, hble, hdomb, hDe, ?_, hbeb, fun i => min_le_right _ _, hbe1'⟩⟩
  have hmono := genericChange_psi_mono (tailGauge g) (fun i => min_le_left (V.w i) (r i))
  have hc : (tailGauge g).c (Fin.last n) = g.c (Fin.last (n + 1)) := by
    simp [tailGauge, Fin.tail, Fin.succ_last]
  rw [hc] at hVpsi
  exact hmono.trans hVpsi

end LimitLemma

end LargeCharacteristic

end
