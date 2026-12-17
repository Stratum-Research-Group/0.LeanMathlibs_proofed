import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.DegreePiece
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {L : Subalgebra k K'} {x g : K'} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mul_mem_boundaryMonoid {π : IdealSheaf k K'} {R : Subalgebra k K'} {m m' : K'} (hm : m ∈ boundaryMonoid π R) (hm' : m' ∈ boundaryMonoid π R) :
    m * m' ∈ boundaryMonoid π R := by
  refine ⟨mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  obtain ⟨-, n', hn'⟩ := hm'.2.2 hf
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨c', hc', hce'⟩ := mem_spanIn_singleton.1 hn'
  refine ⟨hfR, n + n', mem_spanIn_singleton.2 ⟨c * c', mul_mem hc hc', ?_⟩⟩
  rw [pow_add, hce, hce']
  ring

theorem one_mem_boundaryMonoid {π : IdealSheaf k K'} {R : Subalgebra k K'} (hπ : π R ⊆ R) : (1 : K') ∈ boundaryMonoid π R :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨hπ hf, 1, mem_spanIn_singleton.2 ⟨f, hπ hf, by ring⟩⟩⟩

theorem mem_boundaryMonoid_of_mul_eq {π : IdealSheaf k K'} {R : Subalgebra k K'} {χ d n : K'} (hχ : χ ∈ R) (hd : d ∈ R) (hn : n ∈ boundaryMonoid π R)
    (he : χ * d = n) : χ ∈ boundaryMonoid π R := by
  refine ⟨hχ, fun h => hn.2.1 (by rw [← he, h, zero_mul]), fun f hf => ?_⟩
  obtain ⟨hfR, m, hm⟩ := hn.2.2 hf
  obtain ⟨c, hc, hce⟩ := mem_spanIn_singleton.1 hm
  exact ⟨hfR, m, mem_spanIn_singleton.2 ⟨c * d, mul_mem hc hd, by rw [hce, ← he]; ring⟩⟩

theorem ideal_subset_of_mem_boundaryMonoid {π : IdealSheaf k K'} {R : Subalgebra k K'} {T : K'} (hT : T ∈ boundaryMonoid π R) : π R ⊆ R :=
  fun _ hf => (hT.2.2 hf).1
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'} {π' : IdealSheaf k K'} {R' : Subalgebra k K'}
  {Gh : Set K}

def IsBihomogeneous (G' : TorusGrading k K' (j + 1)) (T : K') (x : K') : Prop :=
  ∃ a : ℤ, x ∈ degreePiece (K := K) T a ∧ ∃ d : Fin j → ℤ, x ∈ G'.pc (Fin.snoc d a)

theorem isBihomogeneous_mul (hT0 : T ≠ 0) {x y : K'} (hx : IsBihomogeneous (K := K) G' T x) (hy : IsBihomogeneous (K := K) G' T y) :
    IsBihomogeneous (K := K) G' T (x * y) := by
  obtain ⟨a, ha, d, hd⟩ := hx
  obtain ⟨b, hb, e, he⟩ := hy
  refine ⟨a + b, mul_mem_degreePiece_add hT0 ha hb, d + e, ?_⟩
  rw [← snoc_add_snoc]
  exact G'.mul _ _ _ _ hd he

theorem isBihomogeneous_inv (hT0 : T ≠ 0) {x : K'} (hx : IsBihomogeneous (K := K) G' T x) : IsBihomogeneous (K := K) G' T x⁻¹ := by
  obtain ⟨a, ha, d, hd⟩ := hx
  refine ⟨-a, inv_mem_degreePiece_neg hT0 ha, -d, ?_⟩
  rw [← neg_snoc]
  exact G'.inv _ _ hd

theorem mem_boundaryMonoid_and_isBihomogeneous_of_mem_closure (hT0 : T ≠ 0) (hup : ∀ d f, f ∈ G.pc d → algebraMap K K' f ∈ G'.pc (Fin.snoc d 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (hGh : ∀ h ∈ Gh, (∃ d, h ∈ G.pc d) ∧ algebraMap K K' h ∈ boundaryMonoid π' R')
    (hTm : T ∈ boundaryMonoid π' R') {x : K'} (hx : x ∈ Submonoid.closure ((algebraMap K K') '' Gh ∪ {T})) :
    x ∈ boundaryMonoid π' R' ∧ IsBihomogeneous (K := K) G' T x := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨h, hh, rfl⟩ | hx
    · obtain ⟨⟨d, hd⟩, hm⟩ := hGh h hh
      exact ⟨hm, 0, algebraMap_mem_degreePiece_zero T h, d, hup d h hd⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨hTm, 1, self_mem_degreePiece_one T, 0, hTd⟩
  | one => exact ⟨one_mem_boundaryMonoid (ideal_subset_of_mem_boundaryMonoid hTm), 0, one_mem_degreePiece_zero T, 0, by rw [snoc_zero_zero]; exact G'.one⟩
  | mul x y _ _ hx hy => exact ⟨mul_mem_boundaryMonoid hx.1 hy.1, isBihomogeneous_mul hT0 hx.2 hy.2⟩

theorem ne_zero_and_isBihomogeneous_of_mem_laurentMonomials (hT0 : T ≠ 0) (hup : ∀ d f, f ∈ G.pc d → algebraMap K K' f ∈ G'.pc (Fin.snoc d 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (hGh : ∀ h ∈ Gh, (∃ d, h ∈ G.pc d) ∧ algebraMap K K' h ∈ boundaryMonoid π' R')
    (hTm : T ∈ boundaryMonoid π' R') {χ : K'} (hχ : χ ∈ laurentMonomials ((algebraMap K K') '' Gh ∪ {T})) :
    χ ≠ 0 ∧ IsBihomogeneous (K := K) G' T χ ∧ (χ ∈ R' → χ ∈ boundaryMonoid π' R') := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hχ
  have hn' := mem_boundaryMonoid_and_isBihomogeneous_of_mem_closure (G := G) hT0 hup hTd hGh hTm hn
  have hd' := mem_boundaryMonoid_and_isBihomogeneous_of_mem_closure (G := G) hT0 hup hTd hGh hTm hd
  refine ⟨div_ne_zero hn'.1.2.1 hd0, ?_, fun hR => mem_boundaryMonoid_of_mul_eq hR hd'.1.1 hn'.1 (div_mul_cancel₀ _ hd0)⟩
  rw [div_eq_mul_inv]
  exact isBihomogeneous_mul hT0 hn'.2 (isBihomogeneous_inv hT0 hd'.2)

theorem one_mem_laurentMonomials {S : Set K'} : (1 : K') ∈ laurentMonomials S :=
  ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by rw [div_one]⟩

theorem mul_mem_laurentMonomials {S : Set K'} {x y : K'} (hx : x ∈ laurentMonomials S) (hy : y ∈ laurentMonomials S) : x * y ∈ laurentMonomials S := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hx
  obtain ⟨n', hn', d', hd', hd0', rfl⟩ := hy
  exact ⟨n * n', mul_mem hn hn', d * d', mul_mem hd hd', mul_ne_zero hd0 hd0', by rw [div_mul_div_comm]⟩

theorem div_mem_laurentMonomials {S : Set K'} {x y : K'} (hx : x ∈ laurentMonomials S) (hy : y ∈ laurentMonomials S) (hy0 : y ≠ 0) : x / y ∈ laurentMonomials S := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hx
  obtain ⟨n', hn', d', hd', hd0', rfl⟩ := hy
  have hn0 : n' ≠ 0 := fun h => hy0 (by rw [h, zero_div])
  exact ⟨n * d', mul_mem hn hd', d * n', mul_mem hd hn', mul_ne_zero hd0 hn0, by field_simp⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
