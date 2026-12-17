import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointFamily
open scoped Topology TensorProduct
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ l : ℝ} (L : TowerLevel p G β Kh γ) {ι : Type u} {U : Ultrafilter ι} {zf : ι → (G.E ⊗[Kh] G.E → ℝ)}
  {Rz : ∀ α, Realization Kh l (zf α)} (D : Ultralimit (fun α => (Rz α).H) U)

theorem eventually_witnessesDistLe_of_limitRealization (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    {z : G.E ⊗[Kh] G.E → ℝ} (hz : Tendsto zf (U : Filter ι) (𝓝 z)) {ρ s₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hs₀ : 0 < s₀) (N : ℕ)
    (hb₁ : ∀ α e T, L.IsGraphPoint (Rz α).ι₁ (Rz α).x e T → ‖e‖ ≤ ρ ∧ IsIsometric T ∧
      ∀ e' T', L.IsGraphPoint (Rz α).ι₁ (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hb₂ : ∀ α e T, L.IsGraphPoint (Rz α).ι₂ (Rz α).x e T → ‖e‖ ≤ ρ ∧ IsIsometric T ∧
      ∀ e' T', L.IsGraphPoint (Rz α).ι₂ (Rz α).x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖)
    (hc₁ : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.IsGraphPoint (Rz α).ι₁ (Rz α).x e T}.encard)
    (hc₂ : ∀ α, (N : ℕ∞) ≤ {e | ∃ T, L.IsGraphPoint (Rz α).ι₂ (Rz α).x e T}.encard)
    (hcR₁ : {e | ∃ T, L.IsGraphPoint (D.limitRealization hC hl0 hz).ι₁ (D.limitRealization hC hl0 hz).x e T}.encard ≤ N)
    (hcR₂ : {e | ∃ T, L.IsGraphPoint (D.limitRealization hC hl0 hz).ι₂ (D.limitRealization hC hl0 hz).x e T}.encard ≤ N)
    {m₀ r : ℕ} (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (f : Fin r → G.E[X])
    (hfs : ∀ s, (f s).Separable) (hfb : ∀ s, (f s).eval (b s) = 0)
    (hmap : ∀ α s e₁ T₁ e₂ T₂, L.IsGraphPoint (Rz α).ι₁ (Rz α).x e₁ T₁ → L.IsGraphPoint (Rz α).ι₂ (Rz α).x e₂ T₂ →
      (f s).map T₁ = (f s).map T₂)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hw : L.WitnessesDistLe M b (D.limitRealization hC hl0 hz) c₁) :
    ∀ᶠ α in (U : Filter ι), L.WitnessesDistLe M b (Rz α) c₂ := by
  obtain ⟨e₁, e₂, T₁, T₂, hp1, hp2, hag, hdl⟩ := hw
  obtain ⟨ef₁, Tf₁, hTf₁, hpf₁, rfl⟩ := exists_family_of_isGraphPoint_toLimit L D hγ hl0 hlγ hρ0 hρ hs₀ N (fun α => (Rz α).ι₁)
    (fun α => (Rz α).iso.1) hb₁ hc₁ hcR₁ e₁ T₁ hp1
  obtain ⟨ef₂, Tf₂, hTf₂, hpf₂, rfl⟩ := exists_family_of_isGraphPoint_toLimit L D hγ hl0 hlγ hρ0 hρ hs₀ N (fun α => (Rz α).ι₂)
    (fun α => (Rz α).iso.2) hb₂ hc₂ hcR₂ e₂ T₂ hp2
  have hD := D.eventually_distLe_of_toLimit_distLe_lt M Tf₁ Tf₂ _ _ hdl hc
  have hA : ∀ s, ∀ᶠ α in (U : Filter ι), Tf₁ α (b s) = Tf₂ α (b s) := fun s =>
    D.eventually_eq_of_toLimit_eq_of_separable (f s) (hfs s) (b s) (hfb s) Tf₁ Tf₂ hTf₁ hTf₂
      (fun α => hmap α s _ _ _ _ (hpf₁ α) (hpf₂ α)) (hag s)
  filter_upwards [hD, Filter.eventually_all.2 hA] with α h1 h2
  exact ⟨ef₁ α, ef₂ α, Tf₁ α, Tf₂ α, hpf₁ α, hpf₂ α, h2, h1⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
