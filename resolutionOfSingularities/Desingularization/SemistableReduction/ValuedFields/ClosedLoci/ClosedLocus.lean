import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.EventualEquality
open scoped Topology TensorProduct
open Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus

variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ l : ℝ} (L : Level p G β Kh γ) {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)}
  {Rz : ∀ α, Realization Kh l (zf α)} (D : UniformLimit (fun α => (Rz α).H) U)

lemma norm_le_of_forall_apply {E : Type*} [NormedField E] {e : Fin j → E} {ρ : ℝ} (h : ‖e‖ ≤ ρ) (m : Fin j) :
    ‖e m‖ ≤ ρ :=
  le_trans (norm_le_pi_norm e m) h

theorem isClosed_locus (hC : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.algebraicClosure.{u}) (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    {z : G.E ⊗[Kh] G.E → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hb₁ : ∀ α e T, L.point (Rz α).ι₁ (Rz α).x e T → ‖e‖ ≤ ρ ∧ iso T)
    (hb₂ : ∀ α e T, L.point (Rz α).ι₂ (Rz α).x e T → ‖e‖ ≤ ρ ∧ iso T)
    (hex₁ : ∀ α, ∃ e T, L.point (Rz α).ι₁ (Rz α).x e T) (hex₂ : ∀ α, ∃ e T, L.point (Rz α).ι₂ (Rz α).x e T)
    {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) {c : ℝ}
    (hev : ∀ᶠ α in (U : Filter ι), L.witness M b (Rz α) c) :
    L.witness M b (D.limitAtZero hC hl0 hz) c := by
  classical
  have hch : ∀ α, ∃ (e₁ e₂ : Fin j → (Rz α).H) (T₁ T₂ : G.E →+* (Rz α).H),
      L.point (Rz α).ι₁ (Rz α).x e₁ T₁ ∧ L.point (Rz α).ι₂ (Rz α).x e₂ T₂ ∧
      (L.witness M b (Rz α) c → (∀ s, T₁ (b s) = T₂ (b s)) ∧ LengthLe G M T₁ T₂ c) := fun α => by
    by_cases h : L.witness M b (Rz α) c
    · obtain ⟨e₁, e₂, T₁, T₂, h1, h2, h3, h4⟩ := h
      exact ⟨e₁, e₂, T₁, T₂, h1, h2, fun _ => ⟨h3, h4⟩⟩
    · obtain ⟨e₁, T₁, h1⟩ := hex₁ α
      obtain ⟨e₂, T₂, h2⟩ := hex₂ α
      exact ⟨e₁, e₂, T₁, T₂, h1, h2, fun h' => absurd h' h⟩
  choose e₁ e₂ T₁ T₂ h1 h2 h3 using hch
  have hx : ∀ α m, ‖(Rz α).x m‖ ≤ l := fun α m => ((Rz α).gauss.1 m).le
  have he₁ : ∀ α m, ‖e₁ α m‖ ≤ ρ := fun α => norm_le_of_forall_apply (hb₁ α _ _ (h1 α)).1
  have he₂ : ∀ α m, ‖e₂ α m‖ ≤ ρ := fun α => norm_le_of_forall_apply (hb₂ α _ _ (h2 α)).1
  have hT₁ : ∀ α x, ‖T₁ α x‖ = ‖x‖ := fun α => (hb₁ α _ _ (h1 α)).2
  have hT₂ : ∀ α x, ‖T₂ α x‖ = ‖x‖ := fun α => (hb₂ α _ _ (h2 α)).2
  have p1 := D.tendsto_point L hγ hl0 hlγ (fun α => (Rz α).ι₁) (fun α => (Rz α).iso.1) (fun α => (Rz α).x) hx
    hρ0 hρ e₁ he₁ T₁ hT₁ h1
  have p2 := D.tendsto_point L hγ hl0 hlγ (fun α => (Rz α).ι₂) (fun α => (Rz α).iso.2) (fun α => (Rz α).x) hx
    hρ0 hρ e₂ he₂ T₂ hT₂ h2
  refine ⟨_, _, _, _, p1, p2, fun s => ?_, ?_⟩
  · exact D.eq_of_eval_eq (hev.mono fun α hα => (h3 α hα).1 s)
  · exact D.dist_le_of_tendsto M T₁ T₂ _ _ (hev.mono fun α hα => (h3 α hα).2)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus
