import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LaurentAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {y : A} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localizationAt_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨Algebra.subset_adjoin (Or.inl b.2), coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem localizationAt_le_localizationAt_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : localizationAt A p ≤ localizationAt A q := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (RadiusTorsor.isUnitIn_comapBase_iff.2 h1)
  · right; apply RadiusTorsor.isUnitIn_comapBase_iff.2; simpa using h1
end

section
variable {k : Type u} [CommRing k]

theorem comapBase_mem_spec_of_mem_spec_normalization (hb : ChartAxioms k) (hk : KrullDomainProperty k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K']
    {A : Subalgebra k K} (hA : IsNormalAffineChart A) {u : K'} (hu : Transcendental K u)
    {R' : Subalgebra k K'} (hR' : R' ∈ spec (normalization (laurentAdjoin A u))) : comapBase R' ∈ spec A := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hAB : ∀ a ∈ A, algebraMap K K' a ∈ normalization (laurentAdjoin A u) := fun a ha =>
    laurentAdjoin_le_normalization A u (adjoinElement_le_laurentAdjoin A u (CubeVariety.mapToExtensionField_le_adjoinElement A u (CubeVariety.algebraMap_mem_mapToExtensionField ha)))
  have hBR' : normalization (laurentAdjoin A u) ≤ R' := RadiusTorsor.le_of_mem_spec hR'
  have hlocR' : IsLocalSubalgebra R' := (hb.spec_iff.1 hR').1
  have hAR : A ≤ comapBase R' := fun a ha => hBR' (hAB a ha)
  obtain ⟨R0, ⟨hR0, hdom⟩, -⟩ := hb.centre (isLocalSubalgebra_comapBase hlocR') hAR
  suffices hle : comapBase R' ≤ R0 by
    have : comapBase R' = R0 := le_antisymm hle hdom.1
    rw [this]; exact hR0
  intro x hx
  have hA0 := RadiusTorsor.le_of_mem_spec hR0
  refine (hk.mem ⟨A, hA, hR0⟩).2 (fun ξ hξ hdvr => ?_)
  have hξA : ξ ∈ spec A := hb.trans hR0 hξ
  have hR0ξ : R0 ≤ ξ := RadiusTorsor.le_of_mem_spec hξ
  obtain ⟨pξ, hpξ, hpξu, -, -⟩ := hb.atPrime (hA0.trans hR0ξ) hξA
  obtain ⟨Q, hQ, hQu, hR'eq, -⟩ := hb.atPrime hBR' hR'
  have hpQ : pξ ≤ Q.comap (toNormalizedLaurentHom A u) := by
    intro a ha
    rw [Ideal.mem_comap, hQu]
    intro hU
    have hUR : IsUnitIn (comapBase R') (a : K) := RadiusTorsor.isUnitIn_comapBase_iff.2 hU
    have hnU0 : ¬ IsUnitIn R0 (a : K) := fun h => (hpξu a).1 ha (isUnitIn_of_le hR0ξ h)
    exact (hdom.2 ⟨hA0 a.2, hnU0⟩).2 hUR
  obtain ⟨P, hPQ, hP, hPc⟩ := exists_isPrime_le_comap_toNormalizedLaurentHom_eq hA hu Q pξ hpQ
  have hR'ξ' : R' ≤ localizationAt (normalization (laurentAdjoin A u)) P := hR'eq ▸ localizationAt_le_localizationAt_of_le hPQ
  have hxξ' : algebraMap K K' x ∈ localizationAt (normalization (laurentAdjoin A u)) P := hR'ξ' hx
  have hval : IsValuationSubalgebra ξ := hk.val (hb.pt ⟨A, hA, hξA⟩).2.2.1 hdvr
  by_contra hxn
  have hx0 : x ≠ 0 := fun h => hxn (h ▸ ξ.zero_mem)
  have hxi : x⁻¹ ∈ ξ := (hval x).resolve_left hxn
  obtain ⟨a, ha, s, hs, hsU, hxe⟩ := ((hb.spec_iff.1 hξA).2).2 _ hxi
  have has : a = x⁻¹ * s := by rw [hxe]; field_simp [hsU.2.1]
  have ha0 : a ≠ 0 := by rw [has]; exact mul_ne_zero (inv_ne_zero hx0) hsU.2.1
  have hanU : ¬ IsUnitIn ξ a := by
    intro haU
    apply hxn
    have : x = s * a⁻¹ := by
      rw [has, mul_inv, inv_inv, mul_left_comm, mul_inv_cancel₀ hsU.2.1, mul_one]
    rw [this]; exact ξ.mul_mem hsU.1 haU.2.2
  have haP : toNormalizedLaurentHom A u ⟨a, ha⟩ ∈ P := by
    have : (⟨a, ha⟩ : A) ∈ pξ := (hpξu ⟨a, ha⟩).2 hanU
    rw [← hPc] at this; exact this
  have hsP : toNormalizedLaurentHom A u ⟨s, hs⟩ ∉ P := by
    intro h
    have : (⟨s, hs⟩ : A) ∈ pξ := by rw [← hPc]; exact h
    exact (hpξu ⟨s, hs⟩).1 this hsU
  apply not_isUnitIn_localizationAt_of_mem hP haP
  have hsU' := isUnitIn_localizationAt_of_not_mem hsP
  refine ⟨?_, ?_, ?_⟩
  · exact Algebra.subset_adjoin (Or.inl (toNormalizedLaurentHom A u ⟨a, ha⟩).2)
  · show algebraMap K K' a ≠ 0
    exact (_root_.map_ne_zero _).2 ha0
  · show (algebraMap K K' a)⁻¹ ∈ _
    have : (algebraMap K K' a)⁻¹ = algebraMap K K' x * (algebraMap K K' s)⁻¹ := by
      rw [has, ← map_inv₀, ← map_inv₀, ← map_mul]; congr 1; field_simp
    rw [this]
    exact mul_mem hxξ' hsU'.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k : Type u) [CommRing k] (hb : ChartAxioms k) (hk : KrullDomainProperty k) : RadiusTorsorRestrictMemSpecOfMemChart k := by
  intro K _ _ _ j F W V' N D r hH K' _ _ _ _ T hT hTK R' hR' A m₁ m₂ hD hRA
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  exact LaurentAdjoin.comapBase_mem_spec_of_mem_spec_normalization hb hk hD.1 (u := radiusTorsorUnit m₁ m₂ r T) (RadiusTorsor.transcendental_radiusTorsorUnit h₁ h₂ hr hT) hRA

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
