import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal
import Foliation.AllRanks.Local.GradedData.KummerGradingLocal
import Foliation.AllRanks.Local.GradedData.KummerNormalisationBasics

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.CompleteModels Statement.RationalCharts Polynomial Curves.LocalToGlobal

section Glue

variable {k : Type u} [Field k] {E : Type u} [Field E] [Algebra k E]
  (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)

def baseSubalgebra : Subalgebra k K := O.comap K.val

theorem mem_baseSubalgebra (z : K) : z ∈ baseSubalgebra K O ↔ (z : E) ∈ O := Iff.rfl

def baseToField : O →+* K where
  toFun a := ⟨a, hOK a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

include hOK in
theorem isIntegral_iff_isIntegralOverSubalgebra_baseSubalgebra (x : E) : IsIntegral O x ↔ IsIntegralOverSubalgebra (baseSubalgebra K O) x :=
  isIntegral_iff_isIntegralOverSubalgebra (baseSubalgebra K O) (baseToField K O hOK) (fun _ => rfl)
    (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨c, rfl⟩; exact c.2⟩) x

theorem isIntegralOverSubalgebra_coe_iff (Kp : IntermediateField K E) (x : Kp) : IsIntegralOverSubalgebra (baseSubalgebra K O) x ↔ IsIntegralOverSubalgebra (baseSubalgebra K O) (x : E) := by
  unfold IsIntegralOverSubalgebra
  have key : ∀ p : Polynomial K, ((p.eval₂ (algebraMap K Kp) x : Kp) : E) = p.eval₂ (algebraMap K E) (x : E) := by
    intro p
    have h := Polynomial.hom_eval₂ p (algebraMap K Kp) (algebraMap Kp E) x
    rw [← IsScalarTower.algebraMap_eq] at h
    exact h
  constructor
  · rintro ⟨p, hp, hc, h0⟩
    exact ⟨p, hp, hc, by rw [← key, h0]; rfl⟩
  · rintro ⟨p, hp, hc, h0⟩
    exact ⟨p, hp, hc, Subtype.ext (by rw [key, h0]; rfl)⟩

theorem adjoin_eq_top_iff_adjoin_coe (Kp : IntermediateField K E) (S : Set Kp) :
    IntermediateField.adjoin K S = ⊤ ↔ IntermediateField.adjoin K (Subtype.val '' S) = Kp := by
  have h1 : (IntermediateField.adjoin K S).map Kp.val = IntermediateField.adjoin K (Subtype.val '' S) :=
    IntermediateField.adjoin_map K S Kp.val
  have h2 : (⊤ : IntermediateField K Kp).map Kp.val = Kp := by
    ext x
    rw [IntermediateField.mem_map]
    constructor
    · rintro ⟨y, -, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  constructor
  · intro h; rw [← h1, h, h2]
  · intro h
    apply IntermediateField.map_injective Kp.val
    rw [h1, h2, h]

theorem adjoin_insert_primitiveRoot_eq {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) {r : ℕ} (n : Fin r → E) :
    IntermediateField.adjoin K (insert ζ (Set.range n)) =
      IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ m = 1}) := by
  haveI : NeZero m := NeZero.of_pos hm
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Or.inr hζ.pow_eq_one)
    · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | hz)
    · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨i, rfl⟩)
    · obtain ⟨t, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)) t

variable {r : ℕ}

def kummerField (n : Fin r → E) (m : ℕ) : IntermediateField K E :=
  IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ m = 1})

theorem mem_Kprime_iff_mem_kummerField (n : Fin r → E) (m : ℕ) (x : E) : x ∈ kummerExtension K n m ↔ x ∈ kummerField K n m := Iff.rfl

def kummerGenerators (n : Fin r → E) (m : ℕ) : Fin r → kummerField K n m :=
  fun i => ⟨n i, IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)⟩

def kummerRootOfUnity (n : Fin r → E) (m : ℕ) (ζ : E) (hζ : ζ ^ m = 1) : kummerField K n m :=
  ⟨ζ, IntermediateField.subset_adjoin K _ (Or.inr hζ)⟩

def kummerNormalization (n : Fin r → E) (m : ℕ) : Subalgebra k (kummerField K n m) :=
  (Statement.RationalCharts.kummerNormalization K O n m).comap ((kummerField K n m).val.restrictScalars k)

theorem mem_kummerNormalization (n : Fin r → E) (m : ℕ) (x : kummerField K n m) : x ∈ kummerNormalization K O n m ↔ (x : E) ∈ Statement.RationalCharts.kummerNormalization K O n m := Iff.rfl

def kummerRadicands (G : Fin r → E) (hG : ∀ i, G i ∈ O) : Fin r → K := fun i => ⟨G i, hOK _ (hG i)⟩

include hOK in
theorem mem_kummerNormalization_iff_isIntegralOverSubalgebra (n : Fin r → E) (m : ℕ) (x : kummerField K n m) : x ∈ kummerNormalization K O n m ↔ IsIntegralOverSubalgebra (baseSubalgebra K O) x := by
  rw [mem_kummerNormalization, isIntegralOverSubalgebra_coe_iff, ← isIntegral_iff_isIntegralOverSubalgebra_baseSubalgebra K O hOK]
  show (x : E) ∈ (integralClosure O E).restrictScalars k ∧ (x : E) ∈ kummerExtension K n m ↔ _
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

noncomputable def baseSubalgebraEquiv : baseSubalgebra K O ≃+* O :=
  equivOfEmbedding (algebraMap K E) (baseSubalgebra K O) O (fun _ => Iff.rfl) (fun p hp => ⟨⟨p, hOK p hp⟩, rfl⟩)

include hOK in

theorem setup_kummerField [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) {m : ℕ} (hm : 0 < m) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (G n : Fin r → E) (hG : ∀ i, G i ∈ O) (hn : ∀ i, n i ^ m = G i) :
    GradedData.KummerRootData (baseSubalgebra K O) m (kummerRadicands K O hOK G hG) (kummerGenerators K n m) (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (kummerNormalization K O n m) := by
  have e := baseSubalgebraEquiv K O hOK
  refine ⟨IsLocalRing.of_surjective' (e.symm : O →+* baseSubalgebra K O) e.symm.surjective,
    isNoetherianRing_of_ringEquiv O e.symm, IsIntegrallyClosed.of_equiv e.symm, ?_, hm, fun i => hG i,
    fun i => Subtype.ext (by simp [kummerGenerators, kummerRadicands, hn]), ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hfrac x x.2
    refine ⟨⟨a, hOK a ha⟩, ha, ⟨b, hOK b hb⟩, hb, fun h => hb0 (congrArg Subtype.val h), Subtype.ext ?_⟩
    simp [hx]
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := (kummerField K n m).val) Subtype.val_injective).1 hζ
  · rw [adjoin_eq_top_iff_adjoin_coe]
    have : Subtype.val '' (insert (kummerRootOfUnity K n m ζ hζ.pow_eq_one) (Set.range (kummerGenerators K n m))) = insert ζ (Set.range n) := by
      rw [Set.image_insert_eq, ← Set.range_comp]; rfl
    rw [this, adjoin_insert_primitiveRoot_eq K hm hζ]; rfl
  · ext x
    exact mem_kummerNormalization_iff_isIntegralOverSubalgebra K O hOK n m x

end Glue

end Foliation.AllRanks.Local.Slicing
