import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentationUniqueness
import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem forall₂_of_forall₂_of_forall₂ {α β γ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop}
    (h : ∀ a b c, P a b → Q a c → S b c) : ∀ {as : List α} {bs : List β} {cs : List γ},
    List.Forall₂ P as bs → List.Forall₂ Q as cs → List.Forall₂ S bs cs
  | _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, List.Forall₂.cons h₁ t₁, List.Forall₂.cons h₂ t₂ =>
      List.Forall₂.cons (h _ _ _ h₁ h₂) (forall₂_of_forall₂_of_forall₂ h t₁ t₂)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_presentationsAt_of_dominates {V : Desingularization.LogRegularModels.Model k K} (m : PresentationFamily V) {z z' : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates z' z) {p : LocalPresentation k K}
    (hp : p ∈ m.presentationsAt z) : p ∈ m.presentationsAt z' := by
  obtain ⟨i, hpi, R₀, hR₀, hd₀⟩ := hp
  exact ⟨i, hpi, R₀, hR₀, dominates_trans hd hd₀⟩

theorem isUnitIn_of_le {z z' : Subalgebra k K} (h : z ≤ z') {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn z x) : Desingularization.LogRegularModels.IsUnitIn z' x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem hasUnitCoeff_of_le {σ : Type} {z z' : Subalgebra k K} (h : z ≤ z') {F : MvPowerSeries σ K} (hF : HasUnitCoeff z F) :
    HasUnitCoeff z' F := by
  obtain ⟨d, hd⟩ := hF
  exact ⟨d, isUnitIn_of_le h hd⟩

theorem map_id_mvPowerSeries {σ : Type} (F : MvPowerSeries σ K) :
    MvPowerSeries.map (AlgHom.id k K).toRingHom F = F := by
  ext d
  simp
end
end Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.TorusPresentationLift
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem codimLEOfDominatingModel_of_variety (hV : BirationalAlgebra.NormalVarietyProperties k) (hId : BirationalAlgebra.CoherentIdealProperties k) (hP : BirationalAlgebra.SeminormPointProperties k) (hMo : BirationalAlgebra.NormalizedBlowupModelProperties k)
    (hCR : CodAtOfCodimLE k) (hRC : CodimLEOfCodAt k) (hRM : RankInMap k) : CodimLEOfDominatingModel k := by
  intro K _ _ j F F' W V c c' m hM hO hI hG hOv _hE hS hB hC w hw
  obtain ⟨_, _, z', hz', hcz'⟩ := hw
  obtain ⟨z, hz, hdz⟩ := hOv z' hz'
  have hzW : z ∈ W := hO.1 hz
  obtain ⟨⟨w0, hw0, _, hcw0⟩, -⟩ := hMo.surj hM hzW
  have hw0V : w0 ∈ F.tube V := ⟨hw0.1, hw0.2.1, z, hz, hcw0⟩
  have hcod := hCR K j F W V c V hM hO hI (Or.inl rfl) w0 hw0V z hz hcw0 m (hC w0 hw0V)
  have hWv := (hMo.var hM).1
  have hMod := (hMo.var hM).2.2.1
  have hloc : IsLocalSubalgebra z' := hP.cen_loc hcz'
  have hpull : Desingularization.LogRegularModels.pullback F.X F.π z' = Desingularization.LogRegularModels.spanIn z' (Desingularization.LogRegularModels.pullback F.X F.π z) := by
    rw [← hId.pull_pull F.var hWv hMod.1 hloc ⟨z, hzW, hdz⟩, hId.pull_at hWv hzW hloc hdz]
  have hmono : ∀ n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) z, n ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) z' := by
    rintro n ⟨hnz, hn0, hsub⟩
    refine ⟨hdz.1 hnz, hn0, ?_⟩
    rw [hId.pull_self F'.var F'.idl hz']
    intro x hx
    have hx2 := hB z' hz' hx
    rw [hpull] at hx2
    refine rad_subset_rad_singleton_of_spanIn_subset ?_ hx2
    intro y hy
    exact spanIn_subset_rad (hdz.1 hnz) (fun t ht => rad_mono hdz.1 (hsub ht)) (mem_spanIn_of_mem_spanIn_spanIn hy)
  have htor : c'.tor = c.tor := eq_of_isTorusPresentation c'.isTor (by rw [hG]; exact c.isTor)
  have hword : ∀ l, c.IsPresentationWordAt z l → c'.IsPresentationWordAt z' l := by
    rintro l ⟨l', rfl, hl'⟩
    refine ⟨l', by rw [htor], ?_⟩
    exact forall₂_of_forall₂_of_forall₂ (fun mm mm' p h₁ h₂ => by rw [h₁ z' hz']; exact mem_presentationsAt_of_dominates mm hdz h₂) hS hl'
  obtain ⟨l, hl, ρ, n, u, n', u', htr, hi, hrk⟩ := hcod
  have hrk' := hRM (AlgHom.id k K) z z' (by rwa [Subalgebra.map_id]) hloc _ _ hrk
  simp only [map_id_mvPowerSeries] at hrk'
  have hcod' : CodimLEAt c' z' m := by
    refine ⟨l, hword l hl, ρ, n, u, n', u', htr, fun i => ?_, hrk'⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hi i
    exact ⟨hmono _ h1, hmono _ h2, hdz.1 h3, hdz.1 h4, hasUnitCoeff_of_le hdz.1 h5, hasUnitCoeff_of_le hdz.1 h6⟩
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace F'.X F'.X := ⟨fun _ h => h, fun R hR => hV.pt F'.var hR⟩
  exact hRC K j F' F'.X F'.X c' F'.X (hMo.self F').1 hopen F'.inv (Or.inl rfl) w ⟨by assumption, by assumption, z', hz', hcz'⟩ z' hz' hcz' m hcod'

end Desingularization.SemistableReduction.BallFamilies
