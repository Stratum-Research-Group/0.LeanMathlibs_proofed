import Desingularization.CubePatching.UniformizationGerms

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice
open Desingularization.Patching Set
universe u

variable (G : Desingularization.Patching.UniformizationData.{u})

theorem isOpen_setOf_forall_lift_mem (i : ℕ) (f : G.L (i+1) → ℝ) (g : G.L i → ℝ) (hf : Continuous f)
    (hg : Continuous g) {O : Set (G.L (i+1))} (hO : IsOpen O) :
    IsOpen {w | ∀ u, G.pr i u = w → f u = g w → u ∈ O} := by
  have hp : Continuous (G.pr i) := G.pr_cont i
  have : IsClosed (G.pr i '' ({u | f u = g (G.pr i u)} ∩ Oᶜ)) :=
    hp.isClosedMap _ ((isClosed_eq hf (hg.comp hp)).inter hO.isClosed_compl)
  convert this.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_inter_iff]
  constructor
  · rintro H ⟨u, ⟨h1, h2⟩, rfl⟩
    exact h2 (H u rfl h1)
  · rintro H u rfl h1
    by_contra h2
    exact H ⟨u, ⟨h1, h2⟩, rfl⟩

def IsPointwiseSlice (P : ∀ {i}, G.Str i → G.LogFunctionIndex i → Set (G.L i)) : Prop :=
  ∀ i (a b J : G.LogFunctionIndex i) (Ξ : G.Str (i+1)) (s₁ s₂ : G.Str i), ∃ r : G.Str i, ∀ w : G.L i,
    -1 < G.lg a w - G.lg b w → G.lg a w - G.lg b w < 0 →
    (∀ u, G.pr i u = w → G.lg (G.mu i) u = G.lg a w - G.lg b w →
      u ∈ P Ξ (G.pull a) ∧ u ∈ P Ξ (G.pull b) ∧ u ∈ P Ξ (G.pull J)) →
    w ∈ P r J ∧ ∀ s, (s = s₁ ∨ s = s₂) → w ∈ P s a → w ∈ P s b →
      (∀ u, G.pr i u = w → G.lg (G.mu i) u = G.lg a w - G.lg b w →
        u ∈ P Ξ (G.idl (G.up s)) ∧ u ∈ P (G.up s) (G.idl Ξ)) →
      w ∈ P r (G.idl s) ∧ w ∈ P s (G.idl r)

theorem sliceExtension_of_isPointwiseSlice (P : ∀ {i}, G.Str i → G.LogFunctionIndex i → Set (G.L i))
    (hS : ∀ {i} (s : G.Str i) J, G.See s J = interior (P s J)) (H : IsPointwiseSlice G P) : G.SliceExtension := by
  intro i K C₁ C₂ m J Ξ s₁ s₂ _ _ _ h1 h2 hm hK hs1 hs2 he1 he2
  obtain ⟨r, hr⟩ := H i m.num m.den J Ξ s₁ s₂
  set φ : G.L i → ℝ := fun w => G.lg m.num w - G.lg m.den w with hφ
  have hc : Continuous φ := (G.lg_cont _).sub (G.lg_cont _)
  have hmu : Continuous (G.lg (G.mu i)) := G.lg_cont _
  let U : Set (G.L i) := φ ⁻¹' Ioo (-1) 0 ∩ {w | ∀ u, G.pr i u = w →
    G.lg (G.mu i) u = φ w → u ∈ interior (P Ξ (G.pull m.num)) ∩
      (interior (P Ξ (G.pull m.den)) ∩ interior (P Ξ (G.pull J)))}
  have hU : IsOpen U := (isOpen_Ioo.preimage hc).inter
    (isOpen_setOf_forall_lift_mem G i _ _ hmu hc (isOpen_interior.inter (isOpen_interior.inter isOpen_interior)))
  have hCompactSubsetOpen : K ⊆ U := by
    intro w hw
    refine ⟨hm w hw, ?_⟩
    rintro u rfl hu
    obtain ⟨a1, a2, a3⟩ := hK u hw hu
    rw [hS] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  have hr' := fun w (hw : w ∈ U) => hr w hw.1.1 hw.1.2 fun u e e' =>
    ⟨interior_subset (hw.2 u e e').1, interior_subset (hw.2 u e e').2.1,
      interior_subset (hw.2 u e e').2.2⟩
  have key : ∀ (s : G.Str i) (C : Set (G.L i)), (s = s₁ ∨ s = s₂) → C ⊆ K →
      C ⊆ Desingularization.Patching.UniformizationData.principalLocusQFunction s m →
      (∀ u, G.pr i u ∈ C → G.lg (G.mu i) u = m.logAbs (G.pr i u) → u ∈ Desingularization.Patching.UniformizationData.equivLocus Ξ (G.up s)) →
      C ⊆ Desingularization.Patching.UniformizationData.equivLocus r s := by
    intro s C hs hCK hC he
    have hC' : C ⊆ interior (P s m.num) ∩ interior (P s m.den) := by
      intro w hw; have := hC hw; simp only [Desingularization.Patching.UniformizationData.principalLocusQFunction, hS] at this; exact this
    let O' : Set (G.L i) := (U ∩ (interior (P s m.num) ∩ interior (P s m.den))) ∩
      {w | ∀ u, G.pr i u = w → G.lg (G.mu i) u = φ w →
        u ∈ interior (P Ξ (G.idl (G.up s))) ∩ interior (P (G.up s) (G.idl Ξ))}
    have hO' : IsOpen O' := (hU.inter (isOpen_interior.inter isOpen_interior)).inter
      (isOpen_setOf_forall_lift_mem G i _ _ hmu hc (isOpen_interior.inter isOpen_interior))
    have hsub : O' ⊆ P r (G.idl s) ∩ P s (G.idl r) := by
      rintro w' ⟨⟨a1, a2, a3⟩, a4⟩
      exact (hr' w' a1).2 s hs (interior_subset a2) (interior_subset a3) fun u e e' =>
        ⟨interior_subset (a4 u e e').1, interior_subset (a4 u e e').2⟩
    intro w hw
    have hwO : w ∈ O' := by
      refine ⟨⟨hCompactSubsetOpen (hCK hw), hC' hw⟩, ?_⟩
      rintro u rfl hu
      have := he u hw hu
      simp only [Desingularization.Patching.UniformizationData.equivLocus, hS] at this
      exact this
    have hint : w ∈ interior (P r (G.idl s) ∩ P s (G.idl r)) :=
      mem_interior.2 ⟨O', hsub, hO', hwO⟩
    rw [interior_inter] at hint
    simp only [Desingularization.Patching.UniformizationData.equivLocus, hS]
    exact hint
  refine ⟨r, fun w hw => ?_, key s₁ C₁ (Or.inl rfl) h1 hs1 he1, key s₂ C₂ (Or.inr rfl) h2 hs2 he2⟩
  rw [hS]
  exact mem_interior.2 ⟨U, fun w' hw' => (hr' w' hw').1, hU, hCompactSubsetOpen hw⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PointwiseSlice
