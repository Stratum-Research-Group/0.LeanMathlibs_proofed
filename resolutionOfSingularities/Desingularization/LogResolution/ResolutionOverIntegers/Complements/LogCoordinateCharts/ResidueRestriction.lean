import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LogRegularChartMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ] {K KY : Type u} [Field K] [Algebra Λ K] [Field KY] [Algebra Λ KY]

theorem isChartPoint_of_mem {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨⟨s, -, -, hs, rfl⟩, -⟩ := hW
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

noncomputable def restrictResidue (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] K) (RY : Subalgebra Λ KY) (h : RY ≤ η) :
    RY →+* ((RY.comap η.val).map ρ) :=
  ((ρ.comp (Subalgebra.inclusion h)).codRestrict ((RY.comap η.val).map ρ)
    (fun x => ⟨Subalgebra.inclusion h x, x.2, rfl⟩)).toRingHom

theorem restrictResidue_apply (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] K) (RY : Subalgebra Λ KY) (h : RY ≤ η) (x : RY) :
    ((restrictResidue η ρ RY h x : (RY.comap η.val).map ρ) : K) = ρ ⟨x, h x.2⟩ := rfl

theorem restrictResidue_surjective (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] K) (RY : Subalgebra Λ KY) (h : RY ≤ η) :
    Function.Surjective (restrictResidue η ρ RY h) := by
  rintro ⟨y, z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩

theorem mem_ker_restrictResidue_iff (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] K) (RY : Subalgebra Λ KY) (h : RY ≤ η) (x : RY) :
    x ∈ RingHom.ker (restrictResidue η ρ RY h) ↔ ρ ⟨x, h x.2⟩ = 0 := by
  rw [RingHom.mem_ker, ← Subtype.coe_inj, restrictResidue_apply]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
