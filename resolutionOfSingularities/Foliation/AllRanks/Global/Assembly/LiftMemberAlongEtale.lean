import Foliation.AllRanks.Global.Assembly.EtaleFunctorialityOfMembers

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem div_mem_of_flat {S S' : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [AlgebraicGeometry.IsIntegral S'] {E : Type u} [Field E]
    (q : S' ⟶ S) [Flat q] (hη : q (genericPoint S') = genericPoint S)
    (e : S.functionField →+* E) (e' : S'.functionField →+* E)
    (he : e'.comp (Curves.GaloisCharts.functionFieldMapOfGenericPoint q hη).hom = e) (y' : S') {a b : E}
    (ha : a ∈ e '' Curves.GaloisCharts.stalkImage (q y')) (hb : b ∈ e '' Curves.GaloisCharts.stalkImage (q y')) (hb0 : b ≠ 0)
    (hz : a / b ∈ e' '' Curves.GaloisCharts.stalkImage y') : a / b ∈ e '' Curves.GaloisCharts.stalkImage (q y') := by
  have hS : ∀ (x : S), Curves.GaloisCharts.stalkImage x = Set.range (stalkToFunctionField x).hom := fun _ => rfl
  have hS' : ∀ (x : S'), Curves.GaloisCharts.stalkImage x = Set.range (stalkToFunctionField x).hom := fun _ => rfl
  rw [hS] at ha hb ⊢
  rw [hS'] at hz
  obtain ⟨_, ⟨α, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨β, rfl⟩, rfl⟩ := hb
  obtain ⟨_, ⟨γ, rfl⟩, hγ⟩ := hz
  have key : ∀ c, e ((stalkToFunctionField (q y')).hom c) = e' ((stalkToFunctionField y').hom ((q.stalkMap y').hom c)) := by
    intro c
    have hT := Curves.GaloisCharts.stalkToFunctionField_comp_functionFieldMapOfGenericPoint_eq_stalkMap q hη y'
    have h2 := congrArg (fun g => e' (g.hom c)) hT
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    rw [← h2, ← he]
    rfl
  have hinj : Function.Injective (e'.comp (stalkToFunctionField y').hom) :=
    e'.injective.comp (AffineCharts.stalkToFunctionField_injective y')
  have h1 : (q.stalkMap y').hom α = γ * (q.stalkMap y').hom β := by
    apply hinj
    simp only [RingHom.comp_apply, map_mul]
    rw [← key, ← key, hγ, div_mul_cancel₀ _ hb0]
  algebraize [(q.stalkMap y').hom]
  haveI : Module.FaithfullyFlat (S.presheaf.stalk (q y')) (S'.presheaf.stalk y') :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap q y') (q.toLRSHom.prop y')
  have h2 : α ∈ Ideal.span {β} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S'.presheaf.stalk y') (Ideal.span {β})]
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.2 ⟨γ, h1.symm⟩
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton'.1 h2
  refine ⟨_, ⟨δ, rfl⟩, ?_⟩
  rw [← hδ, map_mul, map_mul, mul_div_assoc, div_self hb0, mul_one]

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (P : PrincipalizationRule.{u})
  (hP : IsGoodPrincipalizationRule P) (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E]
  (D D' : Subalgebra k E) (hD : D.FG) (hD' : D'.FG) (hle : D ≤ D') (f : D) (hf : f ≠ 0)
  (hf' : Subalgebra.inclusion hle f ≠ 0)
  [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D' hD').top]
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D hD f hf).seq.top] [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR.1 P k D' hD' _ hf').seq.top]
include hR hP hf hf'

theorem exists_lift_principalizedResolutionLocalRings_of_etale (het : (Subalgebra.inclusion hle).toRingHom.Etale)
    (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f)
    (Q : Ideal D') (hQ : Q.IsPrime)
    (hQc : ∀ a : D, Subalgebra.inclusion hle a ∈ Q ↔ IsNonunitIn (O : Set E) (a : E)) :
    ∃ O' ∈ principalizedResolutionLocalRings R P k D' hD' (Subalgebra.inclusion hle f), O ≤ O' ∧
      ∀ a ∈ D, ∀ b ∈ D, b ≠ 0 → a / b ∈ O' → a / b ∈ O := by
  obtain ⟨q2, hq, hsurj, hfl⟩ := exists_blowup_comparison_of_etale R hR P hP k D D' hD hD' hle f hf hf' het
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR.1 P k D hD f hf hP O).1 hO
  have hpt : specInclusion k D D' hle (⟨Q, hQ⟩ : PrimeSpectrum D') = principalizedSpecToSpec R hR.1 P k D hD f hf y := by
    apply PrimeSpectrum.ext
    ext a
    show Subalgebra.inclusion hle a ∈ Q ↔ _
    rw [hQc a, mem_centre_iff_isNonunitIn R hR.1 P k D hD f hf hP y a, ← hy]
  obtain ⟨y', hy'⟩ := hsurj y ⟨Q, hQ⟩ hpt
  haveI := hfl
  have hη := Curves.GaloisCharts.flat_map_genericPoint q2
  have he := principalizedSpecFunctionFieldEmbedding_comp_blowupComparison R hR P hP k D D' hD hD' hle f hf hf' q2 hq hη
  obtain ⟨O', hO', hO'eq⟩ := exists_principalizedResolutionLocalRings_mem_stalk R hR.1 P k D' hD' _ hf' hP y'
  have hyq : (O : Set E) = principalizedSpecFunctionFieldEmbedding R hR.1 P k D hD f hf hP '' Curves.GaloisCharts.stalkImage (q2 y') := by rw [hy', hy]
  refine ⟨O', hO', ?_, ?_⟩
  · intro z hz
    have hd := ringDominates_of_map q2 hη _ _ he y'
    have hz' : z ∈ (O : Set E) := hz
    rw [hyq] at hz'
    show z ∈ (O' : Set E)
    rw [hO'eq]
    exact hd.1 hz'
  · intro a ha b hb hb0 hab
    have hDO := base_le_of_mem_principalizedResolutionLocalRings R hR.1 P k D hD f hf hP O hO
    have ha' : a ∈ (O : Set E) := hDO ha
    have hb' : b ∈ (O : Set E) := hDO hb
    rw [hyq] at ha' hb'
    have hab' : a / b ∈ (O' : Set E) := hab
    rw [hO'eq] at hab'
    have := div_mem_of_flat q2 hη _ _ he y' ha' hb' hb0 hab'
    rw [← hyq] at this
    exact this

end

end Foliation.AllRanks.Global.Assembly
