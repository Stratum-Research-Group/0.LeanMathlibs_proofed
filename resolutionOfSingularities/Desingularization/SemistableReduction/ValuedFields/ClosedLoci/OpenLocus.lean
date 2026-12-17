import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.CardinalityInjection
open scoped Topology TensorProduct
open Filter Polynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus

variable {p j : ℕ} {P : Type u} [NormedField P] {G : GlobalFrame p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ l : ℝ} (L : Level p G β Kh γ) {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)}
  {Rz : ∀ α, Realization Kh l (zf α)} (D : UniformLimit (fun α => (Rz α).H) U)

theorem isOpen_locus (hC : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.algebraicClosure.{u}) (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    {z : G.E ⊗[Kh] G.E → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) {ρ s₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hs₀ : 0 < s₀) (N : ℕ)
    (hb₁ : ∀ α e T, L.point (Rz α).ι₁ (Rz α).x e T → ‖e‖ ≤ ρ ∧ iso T ∧
      ∀ e' T', L.point (Rz α).ι₁ (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hb₂ : ∀ α e T, L.point (Rz α).ι₂ (Rz α).x e T → ‖e‖ ≤ ρ ∧ iso T ∧
      ∀ e' T', L.point (Rz α).ι₂ (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hc₁ : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.point (Rz α).ι₁ (Rz α).x e T}.encard)
    (hc₂ : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.point (Rz α).ι₂ (Rz α).x e T}.encard)
    (hcR₁ : {e | ∃ T, L.point (D.limitAtZero hC hl0 hz).ι₁ (D.limitAtZero hC hl0 hz).x e T}.encard ≤ N)
    (hcR₂ : {e | ∃ T, L.point (D.limitAtZero hC hl0 hz).ι₂ (D.limitAtZero hC hl0 hz).x e T}.encard ≤ N)
    {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (f : Fin r → G.E[X])
    (hfs : ∀ s, (f s).Separable) (hfb : ∀ s, (f s).eval (b s) = 0)
    (hmap : ∀ α s e₁ T₁ e₂ T₂, L.point (Rz α).ι₁ (Rz α).x e₁ T₁ → L.point (Rz α).ι₂ (Rz α).x e₂ T₂ →
      (f s).map T₁ = (f s).map T₂)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hw : L.witness M b (D.limitAtZero hC hl0 hz) c₁) :
    ∀ᶠ α in (U : Filter ι), L.witness M b (Rz α) c₂ := by
  obtain ⟨e₁, e₂, T₁, T₂, hp1, hp2, hag, hdl⟩ := hw
  obtain ⟨ef₁, Tf₁, hTf₁, hpf₁, rfl⟩ := iUnion_eq_univ L D hγ hl0 hlγ hρ0 hρ hs₀ N (fun α => (Rz α).ι₁)
    (fun α => (Rz α).iso.1) hb₁ hc₁ hcR₁ e₁ T₁ hp1
  obtain ⟨ef₂, Tf₂, hTf₂, hpf₂, rfl⟩ := iUnion_eq_univ L D hγ hl0 hlγ hρ0 hρ hs₀ N (fun α => (Rz α).ι₂)
    (fun α => (Rz α).iso.2) hb₂ hc₂ hcR₂ e₂ T₂ hp2
  have hD := D.eventually_dist_le M Tf₁ Tf₂ _ _ hdl hc
  have hA : ∀ s, ∀ᶠ α in (U : Filter ι), Tf₁ α (b s) = Tf₂ α (b s) := fun s =>
    D.eventually_eval_eq (f s) (hfs s) (b s) (hfb s) Tf₁ Tf₂ hTf₁ hTf₂
      (fun α => hmap α s _ _ _ _ (hpf₁ α) (hpf₂ α)) (hag s)
  filter_upwards [hD, Filter.eventually_all.2 hA] with α h1 h2
  exact ⟨ef₁ α, ef₂ α, Tf₁ α, Tf₂ α, hpf₁ α, hpf₂ α, h2, h1⟩

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClopenFiniteLocus
