import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProdAffineSpaceNormalVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ProductAffineLine
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.Modifications
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isUnitIn_of_dominates {R S : Subalgebra k L} (hd : Dominates S R) {x : L} (hx : x ∈ R) (hU : IsUnitIn S x) :
    IsUnitIn R x := by
  by_contra hn
  exact (hd.2 ⟨hx, hn⟩).2 hU

theorem div_mem_of_mem_spanIn {R T : Subalgebra k L} (h : R ≤ T) {c : L} {S : Set L} (hS : ∀ s ∈ S, s / c ∈ T) :
    ∀ x ∈ spanIn R S, x / c ∈ T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [zero_div]; exact T.zero_mem
  | add a b _ _ ha hb => rw [add_div]; exact T.add_mem ha hb
  | smul t a _ ha => rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact T.mul_mem (h t.2) ha

theorem div_mem_of_mem_spanIn_singleton {R : Subalgebra k L} {a b : L} (hb : b ≠ 0) (h : a ∈ spanIn R {b}) : a / b ∈ R := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h : a ∈ Submodule.span R {b})
  rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self hb, mul_one]; exact r.2

theorem normalization_le_of_isNormal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k L] {A T : Subalgebra k L} (hA : A ≤ T)
    (hT : IsNormal T) : normalization A ≤ T :=
  Algebra.adjoin_le fun x hx => hT x (hB.normal_val.2 fun O hO hTO => hB.normal_val.1 hx O hO (hA.trans hTO))

theorem le_of_mem_spec_of_isUnitIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k L] {A R T : Subalgebra k L} (hR : R ∈ spec A) (hA : A ≤ T)
    (hu : ∀ b ∈ A, IsUnitIn R b → IsUnitIn T b) : R ≤ T := by
  obtain ⟨-, -, hx⟩ := hB.spec_iff.1 hR
  intro x hxR
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx x hxR
  rw [div_eq_mul_inv]; exact T.mul_mem (hA ha) (hu b hb hbu).2.2

theorem spanIn_union_spanIn (R : Subalgebra k L) (S T : Set L) : spanIn R (S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq]
end

section
variable {k K L : Type u} [CommRing k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_comap_algebraMap_iff {T : Subalgebra k L} {x : K} : x ∈ comapBase (K := K) T ↔ algebraMap K L x ∈ T := Iff.rfl

theorem normalization_le_comap_of_isNormal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {A : Subalgebra k K} {T : Subalgebra k L}
    (hA : A ≤ comapBase T) (hT : IsNormal T) : normalization A ≤ comapBase T := by
  have : FaithfulSMul k L := CubeExtension.faithfulSMul_extensionField (K := K)
  intro x hx
  apply hT
  refine hB.normal_val.2 fun O hO hTO => ?_
  exact (ToricExtensionNormalizedBlowup.mem_normalization_iff hB).1 hx (comapBase O) (ToricExtensionNormalizedBlowup.isValuationSubalgebra_comapBase hO) (fun a ha => hTO (hA ha))

theorem le_comap_of_mem_spec_of_isUnitIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) [FaithfulSMul k K] {A R : Subalgebra k K} {T : Subalgebra k L}
    (hR : R ∈ spec A) (hA : A ≤ comapBase T) (hu : ∀ b ∈ A, IsUnitIn R b → IsUnitIn T (algebraMap K L b)) : R ≤ comapBase T := by
  obtain ⟨-, -, hx⟩ := hB.spec_iff.1 hR
  intro x hxR
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hx x hxR
  show algebraMap K L (a / b) ∈ T
  rw [map_div₀, div_eq_mul_inv]; exact T.mul_mem (hA ha) (hu b hb hbu).2.2

theorem algebraMap_div_mem_of_mem_integralClosure (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hIc : IntegralClosureProperties k) [FaithfulSMul k K] {R₀ : Subalgebra k K} {I : Set K} {p : K}
    (hp : p ∈ idealIntegralClosure R₀ I) {T : Subalgebra k L} (hT : IsNormal T) (hR : R₀ ≤ comapBase T) {μ : L}
    (hI : ∀ m ∈ I, algebraMap K L m / μ ∈ T) : algebraMap K L p / μ ∈ T := by
  have : FaithfulSMul k L := CubeExtension.faithfulSMul_extensionField (K := K)
  apply hT
  refine hB.normal_val.2 fun O hO hTO => ?_
  have hpO := (hIc.val.1 hp) (comapBase O) (ToricExtensionNormalizedBlowup.isValuationSubalgebra_comapBase hO) (fun a ha => hTO (hR ha))
  have h2 := CubeExtension.algebraMap_mem_spanIn_image (K := K) (K' := L) (R := comapBase (K := K) O) (R' := O) (fun a ha => ha) hpO
  exact div_mem_of_mem_spanIn le_rfl (fun s hs => by obtain ⟨m, hm, rfl⟩ := hs; exact hTO (hI m hm)) _ h2

theorem algebraMap_mem_span_of_mem_span {R₀ : Subalgebra k K} {R : Subalgebra k L} (hR : R₀ ≤ comapBase R) {P : Set K} {Q : Set L}
    (hPQ : ∀ p ∈ P, algebraMap K L p ∈ Q) {x : K} (hx : x ∈ Submodule.span R₀ P) :
    algebraMap K L x ∈ Submodule.span R Q := by
  have := CubeExtension.algebraMap_mem_spanIn_image (K := K) (K' := L) (R := R₀) (R' := R) (fun a ha => hR ha) (S := P) hx
  exact Submodule.span_mono (by rintro _ ⟨p, hp, rfl⟩; exact hPQ p hp) this

theorem algebraMap_mem_span_pow {R₀ : Subalgebra k K} {R : Subalgebra k L} (hR : R₀ ≤ comapBase R) {P : Set K} {Q : Set L}
    (hPQ : ∀ p ∈ P, algebraMap K L p ∈ Q) (n : ℕ) :
    ∀ x ∈ ((Submodule.span R₀ P) ^ n : Submodule R₀ K),
      algebraMap K L x ∈ ((Submodule.span R Q) ^ n : Submodule R L) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx ⊢
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    exact Submodule.mem_one.2 ⟨⟨algebraMap K L r, hR r.2⟩, rfl⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [map_mul]; exact Submodule.mul_mem_mul (ih a ha) (algebraMap_mem_span_of_mem_span hR hPQ hb)
    · rw [map_add]; exact Submodule.add_mem _ ha hb

theorem mem_spanIn_image_pow_of_mem_span_pow {R₀ : Subalgebra k K} {R : Subalgebra k L} (P : Set K) (n : ℕ) :
    ∀ x ∈ ((Submodule.span R (spanIn R (algebraMap K L '' P))) ^ n : Submodule R L),
      x ∈ spanIn R (algebraMap K L '' ((Submodule.span R₀ P ^ n : Submodule R₀ K) : Set K)) := by
  have hs : Submodule.span R (spanIn R (algebraMap K L '' P)) = Submodule.span R (algebraMap K L '' P) :=
    Submodule.span_eq _
  rw [hs]
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    have h1 : (1 : L) ∈ algebraMap K L '' ((Submodule.span R₀ P ^ 0 : Submodule R₀ K) : Set K) :=
      ⟨1, by rw [pow_zero]; exact Submodule.one_le.1 le_rfl, map_one _⟩
    have : algebraMap R L r = r • (1 : L) := by rw [Algebra.smul_def, mul_one]
    rw [this]
    exact Submodule.smul_mem _ r (Submodule.subset_span h1)
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have hab := Submodule.mul_mem_mul (ih a ha) hb
      change a * b ∈ Submodule.span R _ * Submodule.span R _ at hab
      rw [Submodule.span_mul_span] at hab
      refine Submodule.span_mono ?_ hab
      rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨q * p, ?_, map_mul _ _ _⟩
      rw [pow_succ]
      exact Submodule.mul_mem_mul hq (Submodule.subset_span hp)
    · exact Submodule.add_mem _ ha hb

theorem pullToExtension_eq_spanIn_of_dominates (hV : VarietyProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    {R' : Subalgebra k L} (hloc : IsLocalSubalgebra (comapBase (K := K) R')) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ X)
    (hd : Dominates (comapBase R') R₀) : pullToExtension X J R' = spanIn R' (algebraMap K L '' J R₀) := by
  have hset : {f | ∃ R₁ ∈ X, Dominates (comapBase R') R₁ ∧ f ∈ J R₁} = J R₀ := by
    ext f; constructor
    · rintro ⟨R₁, hR₁, hd₁, hf⟩
      rwa [hV.dom_eq hX hR₁ hR₀ hloc hd₁ hd] at hf
    · intro hf; exact ⟨R₀, hR₀, hd, hf⟩
  unfold pullToExtension; rw [hset]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
