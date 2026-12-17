import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.LinearPartOfPowVarSubst
open MvPowerSeries Matrix Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs

theorem existsRadicialFiberExtensionOfPthRoot_of_pthRootChart {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRC : AlgClosedValuedFields.ExistsPthRootChart k p) (hHom : UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous k) : FiberSystemExtendsAlongPthRoot k p := by
  classical
  intro M M' P _ _ _ _ _ _ _ ι m B y η Ψ z f hP hsep hF hz htop hD
  obtain ⟨D, hDB, hDf⟩ := hD
  have hpp : p.Prime := Fact.out
  have hp0 : 0 < p := hpp.pos
  have hp2 : 2 ≤ p := hpp.two_le
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have : CharP M' p := charP_of_injective_algebraMap (algebraMap k M').injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hP.ac
  set φ : M →+* P := (constantCoeff).comp (Ψ : M →+* MvPowerSeries (Fin m) P) with hφ
  set δ : Fin m → M → P := fun l h => coeff (Finsupp.single l 1) (Ψ h) with hδdef
  have hδ : ∀ l, IsDerivationOn φ ⊤ (δ l) := fun l => isDerivationOn_coeff_single_one (Ψ : M →+* MvPowerSeries (Fin m) P) l
  have hC0 : ∀ (l : Fin m) (x : P), coeff (Finsupp.single l 1) (C x : MvPowerSeries (Fin m) P) = 0 := by
    intro l x; rw [coeff_C, if_neg]; intro h; have := congrArg (fun J => J l) h; simp at this
  have hΨB : ∀ b ∈ B, Ψ b = C (constantCoeff (Ψ b)) := fun b hb => by
    rw [hF.ctr.cst b hb, constantCoeff_C]
  have hδB : ∀ l, ∀ b ∈ B, δ l b = 0 := fun l b hb => by simp only [hδdef]; rw [hΨB b hb, hC0]
  have hA : (derivMatrix y δ).det ≠ 0 := hF.et
  have hφD : IsDerivationOn φ ⊤ (fun h => φ (D h)) := by
    constructor
    · intro x _ y _; rw [map_add, map_add]
    · intro x _ y _; rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hφDB : ∀ b ∈ B, φ (D b) = 0 := fun b hb => by rw [hDB b hb, map_zero]
  have hch := derivationOn_eq_sum_gradientCoords_mul hsep hδ hδB hA (N := ⊤) (fun _ _ => trivial) (fun _ => trivial) hφD hφDB
    (Subfield.mem_top f)
  have hφf : φ (D f) ≠ 0 := (map_ne_zero φ).2 hDf
  obtain ⟨a, hla⟩ : ∃ a, gradientCoords y δ f a ≠ 0 := by
    by_contra hc; push Not at hc
    apply hφf; rw [hch]; exact Finset.sum_eq_zero fun b _ => by rw [hc b, zero_mul]
  set F := Ψ f with hFdef
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun l => ‖coeff (Finsupp.single l 1) F‖)
    ⟨a, Finset.mem_univ a⟩
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := ⟨‖η (ι f)‖, fun I => hF.ctr.contr f I⟩
  have hFi : coeff (Finsupp.single i 1) F ≠ 0 := by
    intro h0
    have hall : ∀ l, δ l f = 0 := fun l => by
      have := hi l (Finset.mem_univ l); rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    apply hla
    have : (fun l => δ l f) = 0 := funext hall
    simp only [gradientCoords, this, mulVec_zero, Pi.zero_apply]
  obtain ⟨-, hpts⟩ := hHom M P m B y (η.comp ι) Ψ hP hsep hF
  have hHN := norm_coeff_pderiv_le_of_isHomogeneous hP hFb (fun a' ha' => by
    obtain ⟨g, τ, -, hg, -, hτ, hτa, hcmp, -⟩ := hpts a' ha'
    exact ⟨g, τ, hg, hτ, hτa, hcmp f⟩) i (fun l => hi l (Finset.mem_univ l))
  obtain ⟨c0, g, hc0, hdet0, -, hg, hgi⟩ := hRC P hP (Fin m) F i hFb hFi hHN
  obtain ⟨c1, κ, G1, hc1, hdet1, hκ0, hG1b, hnf⟩ := exists_subst_eq_smul_X_add_pow hP hFb hHN hc0 hdet0 hg hgi
  obtain ⟨d, hd, hdc, hcd, -⟩ := exists_subst_inverse_coeffsNormLeOne c1 hc1 hdet1
  have hp1 : 1 ≤ p := hpp.one_le
  have h0c1 : ∀ l, constantCoeff (c1 l) = 0 := fun l => (hc1 l).2
  set c : Fin m → MvPowerSeries (Fin m) P := fun l => subst (substPowVar (R := P) p i) (c1 l) with hcdef
  have hc : ∀ l, CoeffsNormLeOne (c l) ∧ constantCoeff (c l) = 0 := fun l =>
    ⟨coeffsNormLeOne_subst (constantCoeff_substPowVar hp1) coeffsNormLeOne_substPowVar (hc1 l).1,
      constantCoeff_subst_eq_zero (hasSubst_substPowVar hp1) (constantCoeff_substPowVar hp1) (h0c1 l)⟩
  have h0c : ∀ l, constantCoeff (c l) = 0 := fun l => (hc l).2
  have hsc : ∀ G : MvPowerSeries (Fin m) P, subst c G = subst (substPowVar (R := P) p i) (subst c1 G) := fun G =>
    (subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero h0c1) (hasSubst_substPowVar hp1) G).symm
  set r := nthRoot p hp0 κ with hrdef
  have hr : r ^ p = κ := nthRoot_pow hp0 κ
  have hr0 : r ≠ 0 := by intro h0; rw [h0, zero_pow hp0.ne'] at hr; exact hκ0 hr.symm
  set G : MvPowerSeries (Fin m) P := r • X i + subst (substPowVar (R := P) p i) G1 with hGdef
  have : CharP (MvPowerSeries (Fin m) P) p :=
    charP_of_injective_algebraMap (algebraMap P (MvPowerSeries (Fin m) P)).injective p
  have hGp : G ^ p = subst c F := by
    rw [hsc, hnf, ← substAlgHom_apply (hasSubst_substPowVar hp1), map_add, map_smul, map_pow,
      substAlgHom_apply, substAlgHom_apply, subst_X (hasSubst_substPowVar hp1), hGdef, add_pow_char, smul_pow, hr]
    simp [substPowVar]
  let φ0 : M →ₐ[k] MvPowerSeries (Fin m) P :=
    ((substAlgHom (hasSubst_of_constantCoeff_eq_zero h0c)).restrictScalars k).comp Ψ
  have hφ0 : ∀ h, φ0 h = subst c (Ψ h) := fun h => substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero h0c) _
  have hzE : z ∉ ι.fieldRange := by
    rintro ⟨w, hw⟩
    have hwf : w ^ p = f := ι.toRingHom.injective (by
      have hw' : ι w = z := hw
      show ι (w ^ p) = ι f; rw [map_pow, hw', hz])
    apply hDf
    rw [← hwf, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hGφ : G ^ p = φ0 f := by rw [hGp, hφ0]
  obtain ⟨Ψ', hΨ'ι0, hΨ'z⟩ := exists_algHom_extend_of_pow_eq ι hz hzE htop φ0 G hGφ
  have hΨ'ι : ∀ h, Ψ' (ι h) = subst c (Ψ h) := fun h => by rw [hΨ'ι0, hφ0]
  have hctr : UniversalPolydiscs.IsContractivePolydiscMap (B.map ι) η Ψ' := isContractiveFiberMap_map ι η Ψ hF.ctr hc hz htop Ψ' hΨ'ι
  have hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0 := by
    rw [hΨ'z, hGdef, map_add, coeff_smul, coeff_X, if_pos rfl, mul_one,
      coeff_subst_substPowVar_eq_zero_of_ne hp1 G1 _ (fun J => powVarExponent_ne_single_one hp2 J), add_zero]; exact hr0
  have het := det_linearPartMatrix_update_ne_zero ι hsep (Ψ : M →+* MvPowerSeries (Fin m) P) hΨB hA hla hz h0c
    (eq_zero_of_linearPartMatrix_mulVec_eq_zero hp2 i h0c1 (by intro h0; rw [h0, norm_zero] at hdet1; exact zero_ne_one hdet1))
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) hΨ'ι hzi
  have huniv : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (iQ : P →ₐ[k] Q),
      UniversalPolydiscs.IsIsometric iQ → ∀ (σ' : Type) [Fintype σ'] (Ψ'' : M' →ₐ[k] MvPowerSeries σ' Q),
        UniversalPolydiscs.IsContractivePolydiscMap (B.map ι) (iQ.comp η) Ψ'' →
        ∃ τ : Fin m → MvPowerSeries σ' Q, (∀ l, CoeffsNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
          ∀ h, Ψ'' h = subst τ (map (iQ : P →+* Q) (Ψ' h)) := by
    intro Q _ _ _ iQ hiso σ' _ Ψ'' hΨ''
    have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
    have hctrM : UniversalPolydiscs.IsContractivePolydiscMap B (iQ.comp (η.comp ι)) (Ψ''.comp ι) := by
      refine ⟨fun h => hΨ''.const (ι h), fun h I => hΨ''.contr (ι h) I, fun b hb => ?_⟩
      exact hΨ''.cst (ι b) ((IntermediateField.mem_map B).2 ⟨b, hb, rfl⟩)
    obtain ⟨τ0, hτ0, hΨ''ι⟩ := hF.univ Q iQ hiso σ' (Ψ''.comp ι) hctrM
    have hW : Ψ'' z ^ p = subst τ0 (map (iQ : P →+* Q) F) := by
      rw [← map_pow, hz]; exact hΨ''ι f
    obtain ⟨τ, hτ, hτc, hτW⟩ :=
      exists_subst_eq_of_pow_eq_subst_map (iQ : P →+* Q) hiso i hd hdc h0c1 hr hκ0 hnf τ0 hτ0 (Ψ'' z) hW
    refine ⟨τ, hτ, fun h => ?_⟩
    have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
    have hmc : HasSubst (fun l => map (iQ : P →+* Q) (c l)) :=
      hasSubst_of_constantCoeff_zero fun l => by rw [constantCoeff_map, h0c l, map_zero]
    have key := ringHom_ext_of_pow_eq hz htop (Ψ'' : M' →+* MvPowerSeries σ' Q)
      ((substAlgHom (R := Q) hτs).toRingHom.comp
        ((MvPowerSeries.map (iQ : P →+* Q)).comp (Ψ' : M' →+* MvPowerSeries (Fin m) P)))
      (fun h => by
        show Ψ'' (ι h) = substAlgHom hτs (map (iQ : P →+* Q) (Ψ' (ι h)))
        rw [substAlgHom_apply, hΨ'ι, map_subst (hasSubst_of_constantCoeff_eq_zero h0c), subst_comp_subst_apply hmc hτs]
        rw [show (fun l => subst τ (map (iQ : P →+* Q) (c l))) = τ0 from funext hτc]
        exact hΨ''ι h)
      (by
        show Ψ'' z = substAlgHom hτs (map (iQ : P →+* Q) (Ψ' z))
        rw [substAlgHom_apply, hΨ'z, hτW])
    have := congrArg (fun T => T h) key
    simpa [substAlgHom_apply] using this
  set y' := Function.update (fun b => ι (y b)) a z with hy'
  have hind : AlgebraicIndependent B (Function.update y a f) := by
    refine algebraicIndependent_of_det_linearPartMatrix_ne_zero (Ψ : M →+* MvPowerSeries (Fin m) P) hΨB _ ?_
    have hmat : linearPartMatrix (fun b => (Ψ : M →+* MvPowerSeries (Fin m) P) (Function.update y a f b)) =
        (derivMatrix y δ).updateRow a (fun l => ∑ b, gradientCoords y δ f b * derivMatrix y δ b l) := by
      ext b l
      by_cases hb : b = a
      · subst hb
        simp only [linearPartMatrix, of_apply, Function.update_self, updateRow_self, derivMatrix]
        exact sum_gradientCoords_mul_eq hA f l
      · simp only [linearPartMatrix, of_apply, Function.update_of_ne hb, updateRow_ne hb, derivMatrix]; rfl
    rw [hmat, det_updateRow_sum_mul]; exact mul_ne_zero hla hA
  have halg := isAlgebraic_adjoin_update_of_algebraicIndependent hsep hind
  have hηι : ((η : M' →+* P).comp (ι : M →+* M')) = φ := by ext h; exact (hF.ctr.const h).symm
  have hδ' : ∀ l, IsDerivationOn ((η : M' →+* P).comp (ι : M →+* M')) ⊤ (δ l) := by rw [hηι]; exact hδ
  have hseps := isSeparable_adjoin_update_pthRoot ι hsep (η : M' →+* P) hδ' hδB hA hla halg hz htop
  have hindM' : AlgebraicIndependent (B.map ι) y' :=
    algebraicIndependent_of_det_linearPartMatrix_ne_zero (Ψ' : M' →+* MvPowerSeries (Fin m) P)
      (fun b hb => by show Ψ' b = C (constantCoeff (Ψ' b)); rw [hctr.cst b hb, constantCoeff_C]) y' het
  refine ⟨y', Ψ', c, ⟨hindM', hseps⟩, ⟨hctr, het, huniv⟩, isRadicialFreeSubst_subst_substPowVar i hc1 hd hdc hcd, hΨ'ι,
    fun g hg => ?_⟩
  obtain ⟨A, hAb, hA'⟩ := exists_sum_subst_mul_smul_X_add_pow i hc hr0 (W := subst d G1)
    (isBdd_subst hd hG1b) (exists_sum_subst_substPowVar_mul_X_pow i hc1 hd hdc hcd) g hg
  have hGW : r • X i + subst c (subst d G1) = G := by
    rw [hsc, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero fun l => (hd l).2) (hasSubst_of_constantCoeff_eq_zero h0c1),
      show (fun s => subst c1 (d s)) = (fun s => (X s : MvPowerSeries (Fin m) P)) from funext hcd,
      subst_self]; rfl
  refine ⟨p, A, fun a => z ^ (a : ℕ), hAb, ?_⟩
  rw [hA']; refine Finset.sum_congr rfl fun a _ => ?_
  rw [hGW, map_pow, hΨ'z]

end Desingularization.SemistableReduction.ArtinSchreierDiscs
