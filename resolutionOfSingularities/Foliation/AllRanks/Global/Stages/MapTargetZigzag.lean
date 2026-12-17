import Foliation.AllRanks.Global.Stages.MoveTransformsByKind

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution

universe u

variable {T T' : Type u} [CommRing T] [CommRing T']

def PointedDatum.mapTarget (φ : T →+* T') (D : PointedDatum.{u, u} T) : PointedDatum.{u, u} T' := ⟨D.M, D.Δ, D.n, φ.comp D.π⟩

theorem ok_mapTarget (φ : T →+* T') {D : PointedDatum.{u, u} T} (hD : D.IsDatumWithIdealInKer) : (D.mapTarget φ).IsDatumWithIdealInKer := by
  refine ⟨hD.1, fun r hr => ?_⟩
  have h0 : D.π r = 0 := RingHom.mem_ker.mp (hD.2 hr)
  show φ (D.π r) = 0
  rw [h0, map_zero]

theorem isMove_mapTarget (φ : T →+* T') {D D' : PointedDatum.{u, u} T} (h : IsMove D D') : IsMove (D.mapTarget φ) (D'.mapTarget φ) := by
  have bc : ∀ {A B : PointedDatum.{u, u} T}, IsBaseChangeMove A B → IsBaseChangeMove (A.mapTarget φ) (B.mapTarget φ) := by
    intro A B hm
    obtain ⟨σ, hr, g, hg, hact, hR, hπ, hn⟩ := hm
    refine ⟨σ, hr, g, hg, hact, hR, ?_, hn⟩
    show (φ.comp B.π).comp σ = φ.comp A.π
    rw [RingHom.comp_assoc, hπ]
  have res : ∀ {A B : PointedDatum.{u, u} T}, IsRestrictionMove A B → IsRestrictionMove (A.mapTarget φ) (B.mapTarget φ) := by
    intro A B hm
    obtain ⟨x, Y, p, ρ, hres, hπ, hn⟩ := hm
    refine ⟨x, Y, p, ρ, hres, ?_, hn⟩
    show (φ.comp B.π).comp p = φ.comp A.π
    rw [RingHom.comp_assoc, hπ]
  rcases h with h | h | h | h
  · exact Or.inl (bc h)
  · exact Or.inr (Or.inl (bc h))
  · exact Or.inr (Or.inr (Or.inl (res h)))
  · exact Or.inr (Or.inr (Or.inr (res h)))

theorem zigzag_mapTarget (φ : T →+* T') {D D' : PointedDatum.{u, u} T} (h : MoveZigzag D D') : MoveZigzag (D.mapTarget φ) (D'.mapTarget φ) := by
  induction h with
  | refl D hD => exact MoveZigzag.refl _ (ok_mapTarget φ hD)
  | head hD hm _ ih => exact MoveZigzag.head (ok_mapTarget φ hD) (isMove_mapTarget φ hm) ih

end Foliation.AllRanks.Global.Stages

end
