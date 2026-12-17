import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncModelStructure
open scoped Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace Domination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma setOf_exists_mem_mul_eq (P Q : Set K) :
    {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b} = P * Q := by
  ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

lemma isPrincipalAt_pullback_of_isPrincipalAt_idealMul (hb : ChartAxioms k) (hi : IdealSheafProperties k) {W : PointSpace k K} (hWv : IsNormalVariety W) {I J : IdealSheaf k K}
    {S : Subalgebra k K} (hL : IsLocalSubalgebra S) (hS : ∃ R ∈ W, Dominates S R)
    (hne : ∃ f ∈ pullback W (idealMul I J) S, f ≠ 0) (hp : IsPrincipalAt (pullback W (idealMul I J)) S) :
    IsPrincipalAt (pullback W I) S ∧ IsPrincipalAt (pullback W J) S := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨f, hf, hf0⟩ := hne
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg] at hf
    obtain ⟨a, -, rfl⟩ := mem_spanIn_singleton.mp hf
    exact hf0 (mul_zero a)
  rw [(hi.pull_ops hWv hL hS).1] at hg
  unfold idealMul at hg
  rw [setOf_exists_mem_mul_eq] at hg
  have hsub : Submodule.span S (pullback W I S * pullback W J S) = Submodule.span S {g} := SetLike.coe_injective hg
  rw [← Submodule.span_mul_span] at hsub
  have hself : ∀ P : IdealSheaf k K, pullback W P S = (Submodule.span S (pullback W P S) : Set K) := fun P => by
    show pullback W P S = spanIn S (pullback W P S)
    unfold pullback; rw [spanIn_idem]
  obtain ⟨a, -, ha⟩ := hb.princ_factor hL hg0 hsub
  rw [mul_comm] at hsub
  obtain ⟨b, -, hb'⟩ := hb.princ_factor hL hg0 hsub
  exact ⟨⟨a, by rw [hself I, ha]; rfl⟩, ⟨b, by rw [hself J, hb']; rfl⟩⟩

end Domination
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
