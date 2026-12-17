import Desingularization.SemistableReduction.LevelSubgroups.ResidueFlowComposition
open scoped Topology
open Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [Algebra k P]

lemma exists_isometric_algEquiv_extending {N : Subfield P} {CC : Subring P} (hCN : CC ≤ N.toSubring)
    (univ : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
      (∀ g, ‖x g‖ = ‖(g : P)‖) →
      (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
      ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ z : M, g z = x z)
    (hkC : ∀ c : k, algebraMap k P c ∈ CC) (x : CC →+* P) (hx : ∀ y : CC, ‖x y‖ = ‖(y : P)‖)
    (hxk : ∀ c : k, x ⟨_, hkC c⟩ = algebraMap k P c) :
    ∃ g : P ≃ₐ[k] P, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ y : CC, g y = x y := by
  classical
  set M := Subfield.closure (CC : Set P)
  let ι : CC →+* M :=
    { toFun := fun y => ⟨y, Subfield.subset_closure y.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra CC M := ι.toAlgebra
  have hι : ∀ y : CC, ((algebraMap CC M y : M) : P) = y := fun _ => rfl
  have hinjι : Function.Injective (algebraMap CC M) := fun a b h => by
    apply Subtype.ext; rw [← hι a, ← hι b, h]
  have : FaithfulSMul CC M := (faithfulSMul_iff_algebraMap_injective CC M).2 hinjι
  have hsurj : ∀ z : M, ∃ a b : CC, z = algebraMap CC M a / algebraMap CC M b := by
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext (by simp [hι, hab])⟩
  have : IsFractionRing CC M := IsFractionRing.of_field CC M hsurj
  have hinj : Function.Injective x := fun a b h => by
    apply Subtype.ext
    have : ‖x (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hx] at this
    simpa [sub_eq_zero] using this
  let xl : M →+* P := IsFractionRing.lift hinj
  have hxl : ∀ y : CC, xl (algebraMap CC M y) = x y := IsFractionRing.lift_algebraMap hinj
  have hMN : M ≤ N := Subfield.closure_le.2 fun z hz => hCN hz
  have hnorm : ∀ z : M, ‖xl z‖ = ‖(z : P)‖ := by
    intro z
    obtain ⟨a, b, rfl⟩ := hsurj z
    rw [map_div₀, hxl, hxl, norm_div, hx, hx]
    simp [hι, norm_div]
  have hk : ∀ (c : k) (h : algebraMap k P c ∈ M), xl ⟨_, h⟩ = algebraMap k P c := by
    intro c h
    have : (⟨_, h⟩ : M) = algebraMap CC M ⟨_, hkC c⟩ := Subtype.ext rfl
    rw [this, hxl, hxk]
  obtain ⟨g, hg, hgx⟩ := univ M xl hMN (fun c => Subfield.subset_closure (hkC c)) hnorm hk
  exact ⟨g, hg, fun y => by rw [← hι y, hgx, hxl]⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.GaussPointCardinality
