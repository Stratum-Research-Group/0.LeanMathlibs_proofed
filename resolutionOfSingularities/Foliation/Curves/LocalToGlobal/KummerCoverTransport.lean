import Foliation.Curves.LocalToGlobal.KummerFieldFiniteGalois
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def subalgebraOver (P R : Subalgebra k E) (hle : P ≤ R) : Subalgebra P E where
  toSubsemiring := R.toSubsemiring
  algebraMap_mem' x := hle x.2

def intermediateFieldOver {K0 : IntermediateField k E} (KT : IntermediateField K0 E) (F : IntermediateField k E)
    (hFK : ∀ x ∈ F, x ∈ KT) : IntermediateField F E :=
  { KT.toSubfield with algebraMap_mem' := fun x => hFK x x.2 }

section
variable (P R : Subalgebra k E) (hle : P ≤ R) {K0 : IntermediateField k E} (KT : IntermediateField K0 E)
  (F : IntermediateField k E) [Algebra P F] [IsScalarTower P F E] (hFK : ∀ x ∈ F, x ∈ KT)

theorem mem_Stil_subalgebraOver_iff {x : E} : x ∈ Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK) ↔
    x ∈ R ⊓ (KT.restrictScalars k).toSubalgebra := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2⟩

def subalgebraInterFieldEquivInf : Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK) ≃+* ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) where
  toFun x := ⟨x.1, (mem_Stil_subalgebraOver_iff P R hle KT F hFK).1 x.2⟩
  invFun x := ⟨x.1, (mem_Stil_subalgebraOver_iff P R hle KT F hFK).2 x.2⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl
  map_add' x y := Subtype.ext rfl

def subalgebraOverEquiv : subalgebraOver P R hle ≃+* R where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_mul' x y := Subtype.ext rfl
  map_add' x y := Subtype.ext rfl

theorem isRegularLocalRing_inf_of_Stil (h : IsRegularLocalRing (Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK))) :
    IsRegularLocalRing ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) :=
  IsRegularLocalRing.of_ringEquiv (subalgebraInterFieldEquivInf P R hle KT F hFK)

theorem essentiallyEtale_inf_of_Stil (hPS : P ≤ R ⊓ (KT.restrictScalars k).toSubalgebra)
    (h : Algebra.EssentiallyEtale P (Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK))) :
    @Algebra.EssentiallyEtale P ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) _ _
      (Subalgebra.inclusion hPS).toRingHom.toAlgebra := by
  letI : Algebra P ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) := (Subalgebra.inclusion hPS).toRingHom.toAlgebra
  obtain ⟨E', i1, i2, het, q, hq, ⟨φ⟩⟩ := h
  exact ⟨E', i1, i2, het, q, hq, ⟨φ.trans (AlgEquiv.ofRingEquiv (f := subalgebraInterFieldEquivInf P R hle KT F hFK)
    (fun p => Subtype.ext rfl))⟩⟩

theorem faithfullyFlat_inf_of_Stil (h : Module.FaithfullyFlat (Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK)) (subalgebraOver P R hle)) :
    @Module.FaithfullyFlat ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) R _ _
      (Subalgebra.inclusion (inf_le_left : R ⊓ (KT.restrictScalars k).toSubalgebra ≤ R)).toRingHom.toAlgebra.toModule := by
  letI : Algebra ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) R :=
    (Subalgebra.inclusion (inf_le_left : R ⊓ (KT.restrictScalars k).toSubalgebra ≤ R)).toRingHom.toAlgebra
  have h1 : (algebraMap (Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK)) (subalgebraOver P R hle)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 h
  have hcomp : algebraMap ↥(R ⊓ (KT.restrictScalars k).toSubalgebra) R =
      ((subalgebraOverEquiv P R hle).toRingHom.comp (algebraMap (Local.Uniformization.subalgebraInterField (subalgebraOver P R hle) (intermediateFieldOver KT F hFK)) (subalgebraOver P R hle))).comp
        (subalgebraInterFieldEquivInf P R hle KT F hFK).symm.toRingHom := RingHom.ext fun x => Subtype.ext rfl
  rw [← RingHom.faithfullyFlat_algebraMap_iff, hcomp]
  refine RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.of_bijective (subalgebraInterFieldEquivInf P R hle KT F hFK).symm.bijective) ?_
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _ h1
    (RingHom.FaithfullyFlat.of_bijective (subalgebraOverEquiv P R hle).bijective)

end

end Foliation.Curves.LocalToGlobal
