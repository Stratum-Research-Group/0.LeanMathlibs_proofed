import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameOrderConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace StableBlowupLevel

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem dominates_refl (R : Subalgebra Λ K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {R₀ R₁ R₂ : Subalgebra Λ K} (h1 : Dominates R₂ R₁) (h0 : Dominates R₁ R₀) :
    Dominates R₂ R₀ := ⟨h0.1.trans h1.1, fun _ h => h1.2 (h0.2 h)⟩

theorem exists_dominates_of_normalizedBlowup_chain {Vs : ℕ → PointSpace Λ K} {Is : ℕ → IdealSheaf Λ K} {L : ℕ}
    (h : ∀ i < L, Vs (i + 1) = normalizedBlowup (Vs i) (Is i)) :
    ∀ n i, i + n ≤ L → ∀ x ∈ Vs (i + n), ∃ R ∈ Vs i, Dominates x R := by
  intro n
  induction n with
  | zero => intro i _ x hx; exact ⟨x, hx, dominates_refl x⟩
  | succ n ih =>
    intro i hi x hx
    rw [← Nat.add_assoc, h (i + n) (by omega)] at hx
    obtain ⟨R₁, hR₁, _, _, _, _, _, _, hd₁⟩ := hx
    obtain ⟨R, hR, hd⟩ := ih i (by omega) R₁ hR₁
    exact ⟨R, hR, dominates_trans hd₁ hd⟩
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem radiusTorsorOfIdeals_congr {K₂ : Type u} [Field K₂] [Algebra Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂] {j : ℕ} (G : TorusGrading Λ K j)
    (V' : PointSpace Λ K) {N N' D : IdealSheaf Λ K} (r : ℕ) (T : K₂) (h : ∀ R ∈ V', N R = N' R) :
    radiusTorsorOfIdeals G V' N D r T = radiusTorsorOfIdeals G V' N' D r T := by
  ext R'
  constructor
  · rintro ⟨A, m₁, m₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    exact ⟨A, m₁, m₂, ⟨h1, h2, h3, h4, h5, h6, h7, fun R hR => by rw [← h R (h3 hR)]; exact h8 R hR⟩, h9⟩
  · rintro ⟨A, m₁, m₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    exact ⟨A, m₁, m₂, ⟨h1, h2, h3, h4, h5, h6, h7, fun R hR => by rw [h R (h3 hR)]; exact h8 R hR⟩, h9⟩

theorem radiusTorsor_eq_space (hI : IdealSheafProperties Λ) {K₂ : Type u} [Field K₂] [Algebra Λ K₂] [Algebra K K₂] [IsScalarTower Λ K K₂]
    {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (F₂ : EquivariantBoundaryVariety Λ K₂ (j + 1)) (r₀ : ℕ) (T : K₂)
    (ht : IsRadiusTorsorFrame F F.X F.π unitIdeal r₀ T F₂) : radiusTorsor F F.X r₀ T = F₂.X := by
  rw [ht.2.2.1]
  exact radiusTorsorOfIdeals_congr F.G F.X r₀ T (fun R hR => hI.pull_self F.var F.idl hR)

theorem isCosupportedIn_of_isMonomialIdealAt (hV : VarietyProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) {m π : IdealSheaf Λ K} (hm : IsCoherentIdeal W m)
    (hmono : ∀ R ∈ W, IsMonomialIdealAt π m R) : IsCosupportedIn W m π := by
  intro R hR f hf
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, -, ⟨g, hgS, hg0⟩, e⟩ := hm A hA hAW
  have hgm : g ∈ m R := by rw [e R hRA]; exact Submodule.subset_span hgS
  have hne : (m R ∩ boundaryMonoid π R).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    have hmR := hmono R hR
    unfold IsMonomialIdealAt at hmR
    rw [hc] at hmR
    rw [hmR] at hgm
    simp [spanIn] at hgm
    exact hg0 hgm
  obtain ⟨m₀, hm₀, hmono₀⟩ := hne
  obtain ⟨hfR, n, hn⟩ := hmono₀.2.2 hf
  exact ⟨hfR, n, Submodule.span_mono (Set.singleton_subset_iff.2 hm₀) hn⟩

theorem isAdmissibleIdeal_idealAdd_idealPow (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J : IdealSheaf Λ K} (hJ : IsCoherentIdeal F.X J)
    (hJi : F.G.IsHomogeneousIdeal F.X J) (M : ℕ) : F.IsAdmissibleIdeal F.X (idealAdd J (idealPow F.π M)) := by
  have hop : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
  have hpow := (hI.ops F.idl F.idl).2.2.1 M
  refine ⟨(hI.ops hJ hpow).2.1, (hI.ops_inv hJ hJi ((hI.ops_inv F.idl F.πinv F.πinv).2.2.1 M)).2.1, ?_⟩
  intro R hR f hf
  rw [hI.pull_self F.var F.idl hR] at hf
  have hfR : f ∈ R := (hI.at_pt hop F.idl hR).1 hf
  refine ⟨hfR, M, ?_⟩
  apply Submodule.subset_span
  apply Submodule.subset_span
  right
  show f ^ M ∈ ((Submodule.span R (F.π R)) ^ M : Submodule R K)
  exact Submodule.pow_mem_pow _ (Submodule.subset_span hf) M

theorem isAdmissibleIdeal_pullback (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V : PointSpace Λ K}
    (hVo : IsOpenSubspace V V) (hO : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X) (hVi : F.G.IsCoveredByHomogeneousCharts V) {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V (pullback F.X J) := by
  obtain ⟨h1, h2, h3⟩ := hI.pull_idl F.var hVo hO hJ.1
  refine ⟨h1, h3 F.G F.inv hVi hJ.2.1, ?_⟩
  intro R hR f hf
  obtain ⟨A, -, hRA, -⟩ := hVo.2 R hR
  have e : pullback F.X (pullback F.X F.π) R = pullback F.X F.π R :=
    hI.pull_pull F.var F.var (fun R' hR' => ⟨R', hR', dominates_refl R'⟩) (hB.spec_iff.1 hRA).1 (hO R hR)
  apply h2 _ hJ.2.2 R hR
  rw [e]
  exact hf
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem stableOfEqOn_isCosupportedIn_boundary {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) :
    StableOfEqOn (fun V J => IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π)) := by
  rintro V J J' h ⟨h1, h2, h3⟩
  refine ⟨fun A hA hAV => ?_, fun A hA hGA hAV => ?_, fun R hR => ?_⟩
  · obtain ⟨S, a, b, c, e⟩ := h1 A hA hAV
    exact ⟨S, a, b, c, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · obtain ⟨S, a, b, e⟩ := h2 A hA hGA hAV
    exact ⟨S, a, b, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · rw [← h R hR]; exact h3 R hR
end

end StableBlowupLevel
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
