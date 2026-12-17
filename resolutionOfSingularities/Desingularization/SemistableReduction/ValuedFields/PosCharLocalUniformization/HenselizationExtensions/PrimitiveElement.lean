import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationExtensions.HenselizationResidueField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ} {x : Fin r → Ω}
  {W : Fin s → Ω} {θ0 : Ω}

set_option synthInstance.maxHeartbeats 150000 in
lemma adjoin_eq_top (T : Finset Ω) :
    adjoin (henselizationExtension w C W θ0 T) (insert (henselizationParameterImage w C W θ0 T) (Set.range (henselizationParameter w C W θ0 T))) = ⊤ := by
  set S' : Set (henselizationFractionField w C W θ0 T) := insert (henselizationParameterImage w C W θ0 T) (Set.range (henselizationParameter w C W θ0 T)) with hS'
  have hF : (adjoin (liftingBase w C) (Set.range (henselizationValuationRing w C W θ0 T) ∪ S') :
      IntermediateField (liftingBase w C) (henselizationFractionField w C W θ0 T)) = ⊤ := by
    have hle : henselizationFractionField w C W θ0 T ≤ lift (adjoin (liftingBase w C) (Set.range (henselizationValuationRing w C W θ0 T) ∪ S')) := by
      show adjoin _ _ ≤ _
      rw [adjoin_le_iff]
      rintro z (⟨l, rfl⟩ | hz)
      · exact (mem_lift (henselizationValuationRing w C W θ0 T l)).2 (subset_adjoin _ _ (Or.inl ⟨l, rfl⟩))
      · rcases hz with rfl | ⟨t, ht, rfl⟩
        · exact (mem_lift (henselizationParameterImage w C W θ0 T)).2 (subset_adjoin _ _ (Or.inr (Set.mem_insert _ _)))
        · exact (mem_lift (henselizationParameter w C W θ0 T ⟨t, ht⟩)).2
            (subset_adjoin _ _ (Or.inr (Set.mem_insert_of_mem _ ⟨⟨t, ht⟩, rfl⟩)))
    rw [eq_top_iff]
    intro z _
    exact (mem_lift z).1 (hle z.2)
  have hle2 : (adjoin (liftingBase w C) (Set.range (henselizationValuationRing w C W θ0 T) ∪ S') :
      IntermediateField (liftingBase w C) (henselizationFractionField w C W θ0 T)) ≤
        (adjoin (henselizationExtension w C W θ0 T) S').restrictScalars (liftingBase w C) := by
    rw [adjoin_le_iff]
    rintro z (⟨l, rfl⟩ | hz)
    · exact (mem_restrictScalars (liftingBase w C)).2
        ((adjoin (henselizationExtension w C W θ0 T) S').algebraMap_mem ⟨henselizationValuationRing w C W θ0 T l, subset_adjoin _ _ ⟨l, rfl⟩⟩)
    · exact (mem_restrictScalars (liftingBase w C)).2 (subset_adjoin _ _ hz)
  rw [hF, top_le_iff, restrictScalars_eq_top_iff] at hle2
  exact hle2

lemma residue_eval_mem (hsh : IsSemistableShape w C x W θ0) (T : Finset Ω) (q : MvPolynomial (Fin s) C)
    (hq : ∀ d, w ((q.coeff d : C) : Ω) ≤ 1) :
    ∃ c ∈ henselizationExtension w C W θ0 T, ((c : henselizationFractionField w C W θ0 T) : residueFieldKaehler w) = TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W q) := by
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one w hsh l).le
  have hm : TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W q) ∈
      (henselizationExtension w C W θ0 T).toSubfield.map ((henselizationFractionField w C W θ0 T).val : henselizationFractionField w C W θ0 T →+* residueFieldKaehler w) := by
    rw [(TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW q hq).2]
    refine _root_.sum_mem fun d _ => mul_mem ?_ (prod_mem fun l _ => _root_.pow_mem ?_ _)
    · exact Subfield.mem_map.2
        ⟨_, (henselizationExtension w C W θ0 T).algebraMap_mem (⟨_, residue_mem_of_mem_integers (q.coeff d)⟩ : liftingBase w C), rfl⟩
    · exact Subfield.mem_map.2 ⟨henselizationValuationRing w C W θ0 T l, subset_adjoin _ _ ⟨l, rfl⟩, rfl⟩
  obtain ⟨c, hc, hce⟩ := Subfield.mem_map.1 hm
  exact ⟨c, hc, hce⟩

lemma isSeparable_root (hsh : IsSemistableShape w C x W θ0) (T : Finset Ω) :
    IsSeparable (henselizationExtension w C W θ0 T) (henselizationParameterImage w C W θ0 T) := by
  obtain ⟨hθ1, P, hPc, -, hroot, hder⟩ := hsh.2.2.1
  have hW : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one w hsh l).le
  exact isSeparable_residueField (henselizationFractionField w C W θ0 T) (henselizationExtension w C W θ0 T) (P.map (evalWeight C W)) hθ1 _
    (fun i => by rw [coeff_map]; exact (TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW _ (hPc i)).1)
    (fun i => by rw [coeff_map]; exact residue_eval_mem hsh T _ (hPc i)) hroot hder

lemma residueSubfield_eq_range (T : Finset Ω) {z : residueFieldKaehler w} (hz : z ∈ TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ0) :
    ∃ c ∈ adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}, ((c : henselizationFractionField w C W θ0 T) : residueFieldKaehler w) = z := by
  set E1 := adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}
  have h : (TameExtensionCompatibility.ResidueReduction.baseResidueField w C W θ0).toSubfield ≤
      E1.toSubfield.map ((henselizationFractionField w C W θ0 T).val : henselizationFractionField w C W θ0 T →+* residueFieldKaehler w) := by
    show Subfield.closure _ ≤ _
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | (⟨l, rfl⟩ | h))
    · obtain ⟨a, ha, -, hca⟩ := c.2
      exact Subfield.mem_map.2 ⟨_, E1.algebraMap_mem
        (algebraMap (liftingBase w C) (henselizationExtension w C W θ0 T) ⟨_, residue_mem_of_mem_integers ⟨a, ha⟩⟩), hca⟩
    · exact Subfield.mem_map.2 ⟨_, E1.algebraMap_mem
        (⟨henselizationValuationRing w C W θ0 T l, subset_adjoin _ _ ⟨l, rfl⟩⟩ : henselizationExtension w C W θ0 T), rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact Subfield.mem_map.2 ⟨henselizationParameterImage w C W θ0 T, mem_adjoin_simple_self _ _, rfl⟩
  obtain ⟨c, hc, hce⟩ := Subfield.mem_map.1 (h hz)
  exact ⟨c, hc, hce⟩

lemma isSeparable_variable (hsh : IsSemistableShape w C x W θ0) (F2 : IntermediateField C Ω)
    (hF2 : (F2 : Set Ω) = henselization w (grothendieckGroup C x W θ0)) (T : Finset Ω) (hT : ∀ t ∈ T, rootInHenselization w F2 t)
    (t : T) : IsSeparable (henselizationExtension w C W θ0 T) (henselizationParameter w C W θ0 T t) := by
  have : Algebra.IsSeparable (henselizationExtension w C W θ0 T) (adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}) :=
    (isSeparable_adjoin_simple_iff_isSeparable _ _).2 (isSeparable_root hsh T)
  obtain ⟨G, -, hGc, hGt, hGd⟩ := hT t t.2
  have h : IsSeparable (adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}) (henselizationParameter w C W θ0 T t) :=
    isSeparable_residueField (henselizationFractionField w C W θ0 T) (adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}) G
      (le_one_of_simple_root (hT t t.2)) _ (fun i => (hGc i).2)
      (fun i => residueSubfield_eq_range T (residueMap_mem_baseResidueField_of_henselization hsh F2 hF2 (hGc i).1 (hGc i).2)) hGt hGd
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable
    (F := henselizationExtension w C W θ0 T) (E := adjoin (henselizationExtension w C W θ0 T) {henselizationParameterImage w C W θ0 T}) h

lemma exists_primitive_element (hsh : IsSemistableShape w C x W θ0) (F2 : IntermediateField C Ω)
    (hF2 : (F2 : Set Ω) = henselization w (grothendieckGroup C x W θ0)) (T : Finset Ω) (hT : ∀ t ∈ T, rootInHenselization w F2 t) :
    ∃ α : henselizationFractionField w C W θ0 T, IsSeparable (henselizationExtension w C W θ0 T) α ∧
      ∀ y : henselizationFractionField w C W θ0 T, ∃ h : Polynomial (henselizationExtension w C W θ0 T), Polynomial.aeval α h = y := by
  classical
  set E := henselizationExtension w C W θ0 T
  set S' : Set (henselizationFractionField w C W θ0 T) := insert (henselizationParameterImage w C W θ0 T) (Set.range (henselizationParameter w C W θ0 T)) with hS'
  have hsepS : ∀ z ∈ S', IsSeparable E z := by
    rintro z (rfl | ⟨t, rfl⟩)
    · exact isSeparable_root hsh T
    · exact isSeparable_variable hsh F2 hF2 T hT t
  have : Finite S' := ((Set.finite_range _).insert _).to_subtype
  have : FiniteDimensional E (adjoin E S') :=
    finiteDimensional_adjoin fun z hz => (hsepS z hz).isIntegral
  have : Algebra.IsSeparable E (adjoin E S') :=
    (isSeparable_adjoin_iff_isSeparable E (henselizationFractionField w C W θ0 T)).2 hsepS
  have htop : adjoin E S' = ⊤ := adjoin_eq_top T
  let e : adjoin E S' ≃ₐ[E] henselizationFractionField w C W θ0 T := (equivOfEq htop).trans topEquiv
  have : FiniteDimensional E (henselizationFractionField w C W θ0 T) := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : Algebra.IsSeparable E (henselizationFractionField w C W θ0 T) := AlgEquiv.Algebra.isSeparable e
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E (henselizationFractionField w C W θ0 T)
  have hαs : IsSeparable E α := Algebra.IsSeparable.isSeparable E α
  refine ⟨α, hαs, fun y => ?_⟩
  have hy : y ∈ E⟮α⟯ := by rw [hα]; trivial
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hαs.isIntegral.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, hh⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationPrimitiveElement
