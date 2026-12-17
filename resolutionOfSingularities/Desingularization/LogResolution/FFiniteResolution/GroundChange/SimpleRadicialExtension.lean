import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ContractionFlows.RadicalFieldExtension
import Desingularization.LogResolution.ContractionFlows.RadicialSubst
import Desingularization.LogResolution.ContractionFlows.SubstLift
import Desingularization.LogResolution.ContractionFlows.BinomialSubstExpansion
import Desingularization.LogResolution.ContractionFlows.PBasisUpdate
import Desingularization.LogResolution.ContractionFlows.FinitePBasisDimension
open MvPowerSeries Matrix IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PthRootChart
open Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution


section
variable {L P : Type u} [Field L] [Field P] {n : ℕ}

lemma coeff_single_one_mul (F G : MvPowerSeries (Fin n) P) (l : Fin n) :
    coeff (Finsupp.single l 1) (F * G) =
      constantCoeff F * coeff (Finsupp.single l 1) G + constantCoeff G * coeff (Finsupp.single l 1) F := by
  have h : ∀ H : MvPowerSeries (Fin n) P,
      coeff (Finsupp.single l 1) H = constantCoeff (MvPowerSeries.pderiv (R := P) l H) := by
    intro H; rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]; simp
  rw [h, h, h, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]

lemma isDerivationOn_coeff_single_one (Φ : L →+* MvPowerSeries (Fin n) P) (l : Fin n) :
    IsDerivationOn ((constantCoeff).comp Φ) ⊤ (fun h => coeff (Finsupp.single l 1) (Φ h)) := by
  constructor
  · intro x _ y _; simp only [map_add]
  · intro x _ y _; simp only [map_mul, RingHom.comp_apply]; rw [coeff_single_one_mul]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {c : Fin n → MvPowerSeries (Fin n) P} (hc : ∀ l, constantCoeff (c l) = 0)
    (f : MvPowerSeries (Fin n) P) : constantCoeff (subst c f) = constantCoeff f := by
  have h : subst c (f - C (constantCoeff f)) + C (constantCoeff f) = subst c f := by
    rw [← substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero hc), map_sub, substAlgHom_apply, substAlgHom_apply, MvPowerSeries.subst_C, sub_add_cancel]
  rw [← h, map_add, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero hc) hc (by simp), constantCoeff_C, zero_add]

end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M'] [Field P]
  {p : ℕ} [Fact p.Prime] [CharP P p] [CharP M p]

theorem det_linearPartMatrix_update_ne_zero (ι : M →ₐ[k] M') {B : IntermediateField k M} {m : ℕ} {y : Fin m → M}
    (hsep : FiberSystems.IsRelativePBasis B y) (Ψ : M →+* MvPowerSeries (Fin m) P)
    (hΨB : ∀ b ∈ B, Ψ b = C (constantCoeff (Ψ b)))
    (hA : (derivationMatrix y (fun l h => coeff (Finsupp.single l 1) (Ψ h))).det ≠ 0)
    {f : M} {a : Fin m} (hla : gradientCoords y (fun l h => coeff (Finsupp.single l 1) (Ψ h)) f a ≠ 0)
    {z : M'} (hz : z ^ p = ι f)
    {c : Fin m → MvPowerSeries (Fin m) P} (hc0 : ∀ l, constantCoeff (c l) = 0) {i : Fin m}
    (hker : ∀ u : Fin m → P, linearPartMatrix c *ᵥ u = 0 → ∀ l, l ≠ i → u l = 0)
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) (hΨ'ι : ∀ h, Ψ' (ι h) = subst c (Ψ h))
    (hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0) :
    (linearPartMatrix fun b => Ψ' (Function.update (fun b => ι (y b)) a z b)).det ≠ 0 := by
  classical
  set δ : Fin m → M → P := fun l h => coeff (Finsupp.single l 1) (Ψ h) with hδdef
  set y' := Function.update (fun b => ι (y b)) a z with hy'
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  set d : M' → P := fun x => ∑ l, u l * coeff (Finsupp.single l 1) (Ψ' x) with hd
  have hdy : ∀ b, d (y' b) = 0 := by
    intro b; have := congrFun hu b
    simp only [mulVec, dotProduct, linearPartMatrix, of_apply, Pi.zero_apply] at this
    rw [hd]; simp only; rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hdD : IsDerivationOn ((constantCoeff).comp Ψ') ⊤ d := by
    constructor
    · intro x _ y _; simp only [hd, map_add, mul_add, Finset.sum_add_distrib]
    · intro x _ y _
      simp only [hd, map_mul, coeff_single_one_mul, RingHom.comp_apply, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring
  set e : M → P := fun h => d (ι h) with he
  have hφ : ∀ h, constantCoeff (Ψ' (ι h)) = constantCoeff (Ψ h) := fun h => by
    rw [hΨ'ι, constantCoeff_subst_of_constantCoeff_eq_zero hc0]
  have heD : IsDerivationOn ((constantCoeff).comp Ψ) ⊤ e := by
    constructor
    · intro x _ y _; simp only [he, map_add]; exact hdD.add _ trivial _ trivial
    · intro x _ y _; simp only [he, map_mul, RingHom.comp_apply]
      rw [hdD.mul _ trivial _ trivial]; simp only [RingHom.comp_apply, hφ]
  have hC0 : ∀ (l : Fin m) (x : P), coeff (Finsupp.single l 1) (C x : MvPowerSeries (Fin m) P) = 0 := by
    intro l x; rw [coeff_C, if_neg]; intro h; have := congrArg (fun J => J l) h; simp at this
  have heB : ∀ b ∈ B, e b = 0 := by
    intro b hb; simp only [he, hd]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hΨ'ι, hΨB b hb, MvPowerSeries.subst_C, hC0, mul_zero]
  have hδ : ∀ l, IsDerivationOn ((constantCoeff).comp Ψ) ⊤ (δ l) := fun l => isDerivationOn_coeff_single_one Ψ l
  have hδB : ∀ l, ∀ b ∈ B, δ l b = 0 := fun l b hb => by simp only [hδdef]; rw [hΨB b hb, hC0]
  have hch := isDerivationOn_eq_sum_gradientCoords_mul (p := p) hsep hδ hδB hA (N := ⊤) rfl (fun _ _ => trivial) (fun _ => trivial) heD heB
    (Subfield.mem_top f)
  have hef : e f = 0 := by
    simp only [he]; rw [← hz, hdD.apply_pow trivial p, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hey : ∀ b, b ≠ a → e (y b) = 0 := by
    intro b hb; simp only [he]
    have : y' b = ι (y b) := Function.update_of_ne hb _ _
    rw [← this]; exact hdy b
  rw [hef, Finset.sum_eq_single a (fun b _ hb => by rw [hey b hb, mul_zero]) (by simp)] at hch
  have hya : e (y a) = 0 := (mul_eq_zero.1 hch.symm).resolve_left hla
  have hey' : ∀ s, e (y s) = 0 := fun s => by
    by_cases hs : s = a
    · rw [hs]; exact hya
    · exact hey s hs
  have he0 := derivation_eq_zero_of_isRelativePBasis (p := p) hsep (N := ⊤) rfl (fun _ _ => trivial) (fun _ => trivial) heD heB hey'
  set v := linearPartMatrix c *ᵥ u with hv
  have hform : ∀ h, e h = ∑ j, δ j h * v j := by
    intro h
    simp only [he, hd, hΨ'ι, coeff_single_one_subst hc0, hv, mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by simp only [linearPartMatrix, of_apply]; ring
  have hAv : derivationMatrix y δ *ᵥ v = 0 := by
    ext b
    have := he0 (y b) trivial
    rw [hform] at this
    simp only [mulVec, dotProduct, derivationMatrix, of_apply, Pi.zero_apply]; rw [← this]
  have hv0 : v = 0 := by
    have hU : IsUnit (derivationMatrix y δ).det := isUnit_iff_ne_zero.2 hA
    have : (derivationMatrix y δ)⁻¹ *ᵥ (derivationMatrix y δ *ᵥ v) = v := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [← this, hAv, mulVec_zero]
  have hul : ∀ l, l ≠ i → u l = 0 := hker u hv0
  have hdz : d z = u i * coeff (Finsupp.single i 1) (Ψ' z) := by
    simp only [hd]; rw [Finset.sum_eq_single i (fun l _ hl => by rw [hul l hl, zero_mul]) (by simp)]
  have hui : u i = 0 := by
    have h1 : d z = 0 := by
      have : y' a = z := Function.update_self _ _ _
      rw [← this]; exact hdy a
    rw [hdz] at h1; exact (mul_eq_zero.1 h1).resolve_right hzi
  apply hu0
  ext l; by_cases hl : l = i
  · rw [hl, hui]; rfl
  · exact hul l hl

end

section
variable {k M M' : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']
  {p : ℕ} [Fact p.Prime] [CharP M' p]

lemma exists_pow_eq_of_sup_adjoin_eq_top {ι : M →ₐ[k] M'} {z : M'} {f : M} (hz : z ^ p = ι f)
    (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤) (x : M') : ∃ h, x ^ p = ι h := by
  let T : Subfield M' := (ι.fieldRange.toSubfield).comap (frobenius M' p)
  have hT : ∀ y, y ∈ T ↔ y ^ p ∈ ι.fieldRange := fun y => Iff.rfl
  let T' : IntermediateField k M' := T.toIntermediateField (fun c => by
    rw [hT, ← map_pow, ← ι.commutes]; exact ⟨_, rfl⟩)
  have hle : ι.fieldRange ⊔ IntermediateField.adjoin k {z} ≤ T' := by
    refine sup_le ?_ ((adjoin_simple_le_iff).2 ?_)
    · rintro _ ⟨h, rfl⟩; show (ι h) ^ p ∈ ι.fieldRange; rw [← map_pow]; exact ⟨_, rfl⟩
    · show z ^ p ∈ ι.fieldRange; rw [hz]; exact ⟨f, rfl⟩
  have hx : x ∈ T' := hle (htop ▸ mem_top)
  obtain ⟨h, hh⟩ := (hT x).1 hx
  exact ⟨h, hh.symm⟩

end

section
variable {P : Type u} [Field P] {n p : ℕ}

lemma linearPartMatrix_substPowVar (hp : 2 ≤ p) (i : Fin n) (j m : Fin n) :
    linearPartMatrix (substPowVar (R := P) p i) j m = if j = i then 0 else if m = j then 1 else 0 := by
  classical
  simp only [linearPartMatrix, of_apply, substPowVar]
  by_cases hj : j = i
  · subst hj; rw [if_pos rfl, if_pos rfl, X_pow_eq, coeff_monomial, if_neg]
    intro h; have := congrArg (fun J => J j) h
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
    split_ifs at this <;> omega
  · rw [if_neg hj, if_neg hj, coeff_X]
    by_cases hm : m = j
    · subst hm; simp
    · rw [if_neg hm, if_neg]; intro h; exact hm (Finsupp.single_left_injective one_ne_zero h)

lemma eq_zero_of_linearPartMatrix_substPowVar_mulVec (hp : 2 ≤ p) (i : Fin n) {c0 : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, constantCoeff (c0 m) = 0) (hdet : (linearPartMatrix c0).det ≠ 0) (u : Fin n → P)
    (hu : linearPartMatrix (fun l => subst (substPowVar p i) (c0 l)) *ᵥ u = 0) : ∀ l, l ≠ i → u l = 0 := by
  classical
  have hex0 : ∀ m, constantCoeff (substPowVar (R := P) p i m) = 0 := constantCoeff_substPowVar (by omega)
  have hL : linearPartMatrix (fun l => subst (substPowVar p i) (c0 l)) = linearPartMatrix c0 * linearPartMatrix (substPowVar (R := P) p i) := by
    ext l m; simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]; rw [coeff_single_one_subst hex0]
  rw [hL, ← mulVec_mulVec] at hu
  have hU : IsUnit (linearPartMatrix c0).det := isUnit_iff_ne_zero.2 hdet
  have h2 : linearPartMatrix (substPowVar (R := P) p i) *ᵥ u = 0 := by
    have : (linearPartMatrix c0)⁻¹ *ᵥ (linearPartMatrix c0 *ᵥ (linearPartMatrix (substPowVar (R := P) p i) *ᵥ u)) = linearPartMatrix (substPowVar (R := P) p i) *ᵥ u := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [← this, hu, mulVec_zero]
  intro l hl
  have := congrFun h2 l
  simp only [mulVec, dotProduct, linearPartMatrix_substPowVar hp, if_neg hl, Pi.zero_apply] at this
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [if_neg hb, zero_mul]) (by simp)] at this
  simpa using this

end

section
variable {k M M' P : Type u} [Field k] [Field M] [Field M'] [Algebra k M] [Algebra k M']
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP M' p] [CharP P p]
  {m : ℕ}

theorem isContractingPolydisc_map_of_pow_eq (ι : M →ₐ[k] M') {B : IntermediateField k M} (η : M' →ₐ[k] P)
    (Ψ : M →ₐ[k] MvPowerSeries (Fin m) P) (hΨ : FiberSystems.IsContractingPolydisc B (η.comp ι) Ψ)
    {c : Fin m → MvPowerSeries (Fin m) P} (hc : ∀ l, AlgClosedValuedFields.CoeffNormLeOne (c l) ∧ constantCoeff (c l) = 0)
    {z : M'} {f : M} (hz : z ^ p = ι f) (htop : ι.fieldRange ⊔ IntermediateField.adjoin k {z} = ⊤)
    (Ψ' : M' →ₐ[k] MvPowerSeries (Fin m) P) (hΨ'ι : ∀ h, Ψ' (ι h) = subst c (Ψ h)) :
    FiberSystems.IsContractingPolydisc (B.map ι) η Ψ' := by
  have hc0 : ∀ l, constantCoeff (c l) = 0 := fun l => (hc l).2
  have hι : ∀ h, constantCoeff (Ψ' (ι h)) = η (ι h) := fun h => by
    rw [hΨ'ι, constantCoeff_subst_of_constantCoeff_eq_zero hc0, hΨ.const]; rfl
  have hconst : ∀ x, constantCoeff (Ψ' x) = η x := by
    have := ringHom_ext_of_pow_eq hz htop ((constantCoeff).comp (Ψ' : M' →+* MvPowerSeries (Fin m) P)) (η : M' →+* P)
      (fun h => hι h) (by
        apply frobenius_inj P p
        simp only [frobenius_def, RingHom.comp_apply, RingHom.coe_coe, ← map_pow, hz]
        exact hι f)
    intro x; exact congrArg (fun F => F x) this
  refine ⟨hconst, fun x I => ?_, fun b hb => ?_⟩
  · obtain ⟨h, hh⟩ := exists_pow_eq_of_sup_adjoin_eq_top hz htop x
    refine norm_coeff_le_of_norm_coeff_pow_le p (norm_nonneg _) (fun J => ?_) I
    rw [← map_pow, hh, hΨ'ι, ← norm_pow, ← map_pow, hh]
    exact norm_coeff_subst_le hc0 (fun l => (hc l).1) (norm_nonneg _) (fun K => hΨ.contr h K) J
  · obtain ⟨b0, hb0, rfl⟩ := (IntermediateField.mem_map B).1 hb
    rw [hΨ'ι, hΨ.cst b0 hb0, MvPowerSeries.subst_C]; rfl

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PthRootChart

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PthRootChart
open MvPowerSeries Matrix Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution Desingularization.LogResolution.FiberSystems

theorem simpleRadicialExtensionFibration_of_existsPthRootChart {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hRC : AlgClosedValuedFields.ExistsPthRootChart k p) (hHom : FiberSystems.FiberSystemHomogeneous k) : Desingularization.LogResolution.ArtinSchreierFlows.SimpleRadicialExtensionFibration k p := by
  classical
  intro M M' P _ _ _ _ _ _ _ ι m B y η Ψ z f hP hsep hF hz htop hD hSm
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
  have hA : (derivationMatrix y δ).det ≠ 0 := hF.et
  have hφD : IsDerivationOn φ ⊤ (fun h => φ (D h)) := by
    constructor
    · intro x _ y _; rw [map_add, map_add]
    · intro x _ y _; rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hφDB : ∀ b ∈ B, φ (D b) = 0 := fun b hb => by rw [hDB b hb, map_zero]
  have hch := isDerivationOn_eq_sum_gradientCoords_mul hsep hδ hδB hA (N := ⊤) rfl (fun _ _ => trivial) (fun _ => trivial) hφD hφDB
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
  obtain ⟨-, hpts⟩ := hHom M P m B y (η.comp ι) Ψ hP hsep hF (FinitePBasisDimension.cardLtResidueField_range_comp η ι hSm)
  have hHN := norm_coeff_formalPartialDeriv_le_of_homogeneous hP hFb (fun a' ha' => by
    obtain ⟨g, τ, -, hg, -, hτ, hτa, hcmp, -⟩ := hpts a' ha'
    exact ⟨g, τ, hg, hτ, hτa, hcmp f⟩) i (fun l => hi l (Finset.mem_univ l))
  obtain ⟨c0, g, hc0, hdet0, -, hg, hgi⟩ := hRC P hP (Fin m) F i hFb hFi hHN
  obtain ⟨c1, κ, G1, hc1, hdet1, hκ0, hG1b, hnf⟩ := exists_subst_eq_smul_X_add_pow hP hFb hHN hc0 hdet0 hg hgi
  obtain ⟨d, hd, hdc, hcd, -⟩ := exists_subst_inverse_of_norm_det_eq_one c1 hc1 hdet1
  have hp1 : 1 ≤ p := hpp.one_le
  have h0c1 : ∀ l, constantCoeff (c1 l) = 0 := fun l => (hc1 l).2
  set c : Fin m → MvPowerSeries (Fin m) P := fun l => subst (substPowVar (R := P) p i) (c1 l) with hcdef
  have hc : ∀ l, CoeffNormLeOne (c l) ∧ constantCoeff (c l) = 0 := fun l =>
    ⟨coeffNormLeOne_subst (constantCoeff_substPowVar hp1) coeffNormLeOne_substPowVar (hc1 l).1,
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
  have hctr : FiberSystems.IsContractingPolydisc (B.map ι) η Ψ' := isContractingPolydisc_map_of_pow_eq ι η Ψ hF.ctr hc hz htop Ψ' hΨ'ι
  have hzi : coeff (Finsupp.single i 1) (Ψ' z) ≠ 0 := by
    rw [hΨ'z, hGdef, map_add, coeff_smul, coeff_X, if_pos rfl, mul_one,
      coeff_subst_substPowVar_eq_zero_of_ne hp1 G1 _ (fun J => substPowVarExponent_ne_single_one hp2 J), add_zero]; exact hr0
  have het := det_linearPartMatrix_update_ne_zero ι hsep (Ψ : M →+* MvPowerSeries (Fin m) P) hΨB hA hla hz h0c
    (eq_zero_of_linearPartMatrix_substPowVar_mulVec hp2 i h0c1 (by intro h0; rw [h0, norm_zero] at hdet1; exact zero_ne_one hdet1))
    (Ψ' : M' →+* MvPowerSeries (Fin m) P) hΨ'ι hzi
  have huniv : ∀ (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (iQ : P →ₐ[k] Q),
      FiberSystems.IsIsometric iQ → ∀ (σ' : Type) [Fintype σ'] (Ψ'' : M' →ₐ[k] MvPowerSeries σ' Q),
        FiberSystems.IsContractingPolydisc (B.map ι) (iQ.comp η) Ψ'' →
        ∃ τ : Fin m → MvPowerSeries σ' Q, (∀ l, CoeffNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
          ∀ h, Ψ'' h = subst τ (map (iQ : P →+* Q) (Ψ' h)) := by
    intro Q _ _ _ iQ hiso σ' _ Ψ'' hΨ''
    have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
    have hctrM : FiberSystems.IsContractingPolydisc B (iQ.comp (η.comp ι)) (Ψ''.comp ι) := by
      refine ⟨fun h => hΨ''.const (ι h), fun h I => hΨ''.contr (ι h) I, fun b hb => ?_⟩
      exact hΨ''.cst (ι b) ((IntermediateField.mem_map B).2 ⟨b, hb, rfl⟩)
    obtain ⟨τ0, hτ0, hΨ''ι⟩ := hF.univ Q iQ hiso σ' (Ψ''.comp ι) hctrM
    have hW : Ψ'' z ^ p = subst τ0 (map (iQ : P →+* Q) F) := by
      rw [← map_pow, hz]; exact hΨ''ι f
    obtain ⟨τ, hτ, hτc, hτW⟩ :=
      exists_subst_lift_of_pow_eq_subst_map (iQ : P →+* Q) hiso i hd hdc h0c1 hr hκ0 hnf τ0 hτ0 (Ψ'' z) hW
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
  have hrel' := Desingularization.LogResolution.ArtinSchreierFlows.PBasisUpdate.isRelativePBasis_map_update_of_pow_eq ι hsep hδ hδB hA hla hz hzE htop
  refine ⟨y', Ψ', c, hrel', ⟨hctr, het, huniv⟩, isRadicialSubst_subst_substPowVar_of_inverse i hc1 hd hdc hcd, hΨ'ι,
    fun g hg => ?_⟩
  obtain ⟨A, hAb, hA'⟩ := exists_sum_subst_mul_pow_smul_X_add_subst i hc hr0 (W := subst d G1)
    (hasBoundedCoeffs_subst hd hG1b) (exists_eq_sum_subst_mul_X_pow i hc1 hd hdc hcd) g hg
  have hGW : r • X i + subst c (subst d G1) = G := by
    rw [hsc, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero fun l => (hd l).2) (hasSubst_of_constantCoeff_eq_zero h0c1),
      show (fun s => subst c1 (d s)) = (fun s => (X s : MvPowerSeries (Fin m) P)) from funext hcd,
      subst_self]; rfl
  refine ⟨p, A, fun a => z ^ (a : ℕ), hAb, ?_⟩
  rw [hA']; refine Finset.sum_congr rfl fun a _ => ?_
  rw [hGW, map_pow, hΨ'z]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PthRootChart
