import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K KY : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  [Field KY] [Algebra k KY] [FaithfulSMul k KY] {F : EquivariantBoundaryVariety k K 0} {FY : EquivariantBoundaryVariety k KY 0}

def imageSubalgebra (e : ClosedEmbedding F FY) (T : Subalgebra k KY) : Subalgebra k K := (T.comap e.η.val).map e.ρ

theorem mem_imageSubalgebra (e : ClosedEmbedding F FY) {T : Subalgebra k KY} {y : K} :
    y ∈ imageSubalgebra e T ↔ ∃ x : e.η, (x : KY) ∈ T ∧ e.ρ x = y := by
  simp only [imageSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap]; rfl

theorem residueMap_mem_imageSubalgebra (e : ClosedEmbedding F FY) {T : Subalgebra k KY} (x : e.η) (hx : (x : KY) ∈ T) :
    e.ρ x ∈ imageSubalgebra e T :=
  (mem_imageSubalgebra e).2 ⟨x, hx, rfl⟩

theorem isUnitIn_genericLocalRing_of_residueMap_ne_zero (e : ClosedEmbedding F FY) {x : e.η} (h : e.ρ x ≠ 0) : IsUnitIn e.η (x : KY) := by
  by_contra h'
  exact h ((e.ker x).2 h')

theorem residueMap_inv (e : ClosedEmbedding F FY) {x : e.η} (hu : IsUnitIn e.η (x : KY)) :
    e.ρ ⟨(x : KY)⁻¹, hu.2.2⟩ = (e.ρ x)⁻¹ := by
  have h1 : x * ⟨(x : KY)⁻¹, hu.2.2⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
  have h2 := congrArg e.ρ h1
  rw [map_mul, map_one] at h2
  exact eq_inv_of_mul_eq_one_right h2

theorem isUnitIn_imageSubalgebra_iff (e : ClosedEmbedding F FY) {T : Subalgebra k KY} (hT : T ≤ e.η) (hl : IsLocalSubalgebra T)
    (x : e.η) (hx : (x : KY) ∈ T) : IsUnitIn (imageSubalgebra e T) (e.ρ x) ↔ IsUnitIn T (x : KY) := by
  constructor
  · intro hu
    obtain ⟨y, hyT, hy⟩ := (mem_imageSubalgebra e).1 hu.2.2
    have hxy : e.ρ (x * y) = 1 := by rw [map_mul, hy, mul_inv_cancel₀ hu.2.1]
    by_contra hn
    have hn' : ¬ IsUnitIn T ((x * y : e.η) : KY) := fun h => hn (NormalAffineChart.IsUnitIn.of_mul_left h hx hyT)
    have hm : ((x * y : e.η) : KY) ∈ T := mul_mem hx hyT
    rcases hl _ hm with h | h
    · exact hn' h
    · have h1 : IsUnitIn e.η ((1 - x * y : e.η) : KY) := by
        have := NormalAffineChart.IsUnitIn.mono hT h
        simpa using this
      have h0 : e.ρ (1 - x * y) = 0 := by rw [map_sub, map_one, hxy, sub_self]
      exact ((e.ker _).1 h0) h1
  · intro hu
    have hu' := NormalAffineChart.IsUnitIn.mono hT hu
    have e1 := residueMap_inv e hu'
    refine ⟨residueMap_mem_imageSubalgebra e x hx, ?_, ?_⟩
    · intro h0
      have := congrArg (· * e.ρ ⟨(x : KY)⁻¹, hu'.2.2⟩) h0
      simp only [zero_mul] at this
      rw [← map_mul, show x * ⟨(x : KY)⁻¹, hu'.2.2⟩ = 1 from Subtype.ext (mul_inv_cancel₀ hu.2.1),
        map_one] at this
      exact one_ne_zero this
    · rw [← e1]
      exact residueMap_mem_imageSubalgebra e _ hu.2.2

def liftSubalgebra (e : ClosedEmbedding F FY) (S : Subalgebra k K) : Subalgebra k KY := (S.comap e.ρ).map e.η.val

theorem mem_liftSubalgebra (e : ClosedEmbedding F FY) {S : Subalgebra k K} {z : KY} :
    z ∈ liftSubalgebra e S ↔ ∃ x : e.η, e.ρ x ∈ S ∧ (x : KY) = z := by
  simp only [liftSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap]; rfl

theorem liftSubalgebra_le_genericLocalRing (e : ClosedEmbedding F FY) (S : Subalgebra k K) : liftSubalgebra e S ≤ e.η := by
  intro z hz
  obtain ⟨x, -, rfl⟩ := (mem_liftSubalgebra e).1 hz
  exact x.2

theorem residueMap_mem_of_mem_liftSubalgebra (e : ClosedEmbedding F FY) {S : Subalgebra k K} {x : e.η} (h : (x : KY) ∈ liftSubalgebra e S) :
    e.ρ x ∈ S := by
  obtain ⟨x', hx', e'⟩ := (mem_liftSubalgebra e).1 h
  rwa [show x = x' from Subtype.ext e'.symm]

theorem isUnitIn_liftSubalgebra (e : ClosedEmbedding F FY) {S : Subalgebra k K} {x : e.η} (h : IsUnitIn S (e.ρ x)) :
    IsUnitIn (liftSubalgebra e S) (x : KY) := by
  have hu := isUnitIn_genericLocalRing_of_residueMap_ne_zero e h.2.1
  refine ⟨(mem_liftSubalgebra e).2 ⟨x, h.1, rfl⟩, hu.2.1, (mem_liftSubalgebra e).2 ⟨⟨(x : KY)⁻¹, hu.2.2⟩, ?_, rfl⟩⟩
  rw [residueMap_inv e hu]
  exact h.2.2

theorem isLocalSubalgebra_liftSubalgebra (e : ClosedEmbedding F FY) {S : Subalgebra k K} (hS : IsLocalSubalgebra S) : IsLocalSubalgebra (liftSubalgebra e S) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_liftSubalgebra e).1 hz
  rcases hS _ hx with h | h
  · exact Or.inl (isUnitIn_liftSubalgebra e h)
  · right
    have : IsUnitIn S (e.ρ (1 - x)) := by rwa [map_sub, map_one]
    simpa using isUnitIn_liftSubalgebra e this

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms
