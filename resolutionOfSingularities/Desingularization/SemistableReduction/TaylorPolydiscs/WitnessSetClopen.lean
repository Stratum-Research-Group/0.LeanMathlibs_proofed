import Desingularization.SemistableReduction.TaylorPolydiscs.EventualWitnessDistance
open scoped Topology TensorProduct
open Filter Polynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem witnessSetClopenOfGap_of_graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} (hP : GraphPointsFiniteSeparated k p) (hW : WitnessIndependentOfRealization k p)
    (hU : ExistsUltralimit.{u}) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hC : Desingularization.NonarchimedeanAnalysis.IsAlgClosedClosure.{u}) : WitnessSetClopenOfGap k p := by
  classical
  intro j P _ _ _ G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1 m₀ r M b c₁ c₂ hFr hc12 hgap
  obtain ⟨ρ, s₀, hρ1, hs₀, hPF⟩ := hP j P G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1
  have hWI := hW j P G β hG Kh γ l L hKh hcK hβK hl0 hlγ hγ0 hγ1
  have hxl : ∀ {z} (R : Realization Kh l z), ‖R.x‖ ≤ l := fun R =>
    (pi_norm_le_iff_of_nonneg hl0.le).2 fun m => (R.gauss.1 m).le
  have key := fun {z} (R : Realization Kh l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR) => hPF R.H ιR R.x h (hxl R)
  set ρ' := max ρ 0 with hρ'
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hρ'1 : ρ' < 1 := max_lt hρ1 one_pos
  set N := p ^ L.r
  let X := ↥(tensorSpectrum Kh G.E G.E)
  let Rz : ∀ α : X, Realization Kh l α.1 := fun α => Classical.choice (hWI α.1 α.2).1
  have hAiff : ∀ α : X, (α.1 ∈ {z | ∃ R : Realization Kh l z, L.WitnessesDistLe M b R c₁}) ↔ L.WitnessesDistLe M b (Rz α) c₁ :=
    fun α => ⟨fun ⟨R, h⟩ => (hWI α.1 α.2).2 m₀ r M b c₁ R (Rz α) h, fun h => ⟨_, h⟩⟩
  have hbd : ∀ {z} (R : Realization Kh l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR) e T, L.IsGraphPoint ιR R.x e T →
      ‖e‖ ≤ ρ' ∧ IsIsometric T ∧ ∀ e' T', L.IsGraphPoint ιR R.x e' T' → e ≠ e' → s₀ ≤ ‖e - e'‖ := fun R ιR h e T hpt => by
    obtain ⟨h1, h2, -, -, -, -, -, h8⟩ := (key R ιR h).1 e T hpt
    exact ⟨h1.trans (le_max_left _ _), h2, h8⟩
  have hcnt : ∀ {z} (R : Realization Kh l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR),
      {e | ∃ T, L.IsGraphPoint ιR R.x e T}.encard = N := fun R ιR h => (key R ιR h).2.2 R.ac
  constructor
  · rw [isClosed_iff_ultrafilter]
    intro z U hUz hAU
    obtain ⟨D⟩ := nonempty_ultralimit hU hA (fun α : X => (Rz α).H) U
    have hz : Tendsto (fun α : X => α.1) (U : Filter X) (𝓝 z.1) :=
      (continuous_subtype_val.tendsto z).mono_left hUz
    obtain ⟨α₀, hα₀⟩ := U.nonempty_of_mem hAU
    obtain ⟨e₀, -, T₀, -, hp₀, -⟩ := (hAiff α₀).1 hα₀
    have hN : (N : ℕ∞) ≠ 0 := by
      rw [← hcnt (Rz α₀) _ (Rz α₀).iso.1, Set.encard_ne_zero]; exact ⟨e₀, T₀, hp₀⟩
    have hex : ∀ {z} (R : Realization Kh l z) (ιR : G.E →+* R.H) (h : IsIsometric ιR), ∃ e T, L.IsGraphPoint ιR R.x e T :=
      fun R ιR h => by
        have := hcnt R ιR h
        rw [← this, Set.encard_ne_zero] at hN
        obtain ⟨e, T, hT⟩ := hN
        exact ⟨e, T, hT⟩
    have hev : ∀ᶠ α in (U : Filter X), L.WitnessesDistLe M b (Rz α) c₁ :=
      Filter.mem_of_superset hAU fun α h => (hAiff α).1 h
    exact ⟨_, witnessesDistLe_limitRealization_of_eventually L D hC hγ0 hl0.le hlγ hz hρ'0 hρ'1
      (fun α e T h => ⟨(hbd (Rz α) _ (Rz α).iso.1 e T h).1, (hbd (Rz α) _ (Rz α).iso.1 e T h).2.1⟩)
      (fun α e T h => ⟨(hbd (Rz α) _ (Rz α).iso.2 e T h).1, (hbd (Rz α) _ (Rz α).iso.2 e T h).2.1⟩)
      (fun α => hex (Rz α) _ (Rz α).iso.1) (fun α => hex (Rz α) _ (Rz α).iso.2) M b hev⟩
  · rw [isOpen_iff_ultrafilter]
    intro z hzA U hUz
    obtain ⟨D⟩ := nonempty_ultralimit hU hA (fun α : X => (Rz α).H) U
    have hz : Tendsto (fun α : X => α.1) (U : Filter X) (𝓝 z.1) :=
      (continuous_subtype_val.tendsto z).mono_left hUz
    obtain ⟨R', hR'⟩ := hzA
    have hw := (hWI z.1 z.2).2 m₀ r M b c₁ R' (D.limitRealization hC hl0.le hz) hR'
    choose f _ hfc hfb hfs using hFr.2.2
    have hmap : ∀ (α : X) (s : Fin r) e₁ T₁ e₂ T₂, L.IsGraphPoint (Rz α).ι₁ (Rz α).x e₁ T₁ →
        L.IsGraphPoint (Rz α).ι₂ (Rz α).x e₂ T₂ → (f s).map T₁ = (f s).map T₂ := by
      intro α s e₁ T₁ e₂ T₂ h₁ h₂
      obtain ⟨-, -, -, k1, k2, -⟩ := (key (Rz α) _ (Rz α).iso.1).1 e₁ T₁ h₁
      obtain ⟨-, -, -, k3, k4, -⟩ := (key (Rz α) _ (Rz α).iso.2).1 e₂ T₂ h₂
      refine map_eq_map_of_eqOn_of_coeff_mem_closure T₁ T₂ _ (fun y hy => ?_) (f s) (hfc s)
      rcases hy with ⟨c, rfl⟩ | ⟨m, rfl⟩
      · rw [k1, k3]; exact (Rz α).agree _ (hcK _)
      · rw [k2, k4]
        congr 1
        ext I
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
        exact (Rz α).agree _ (L.tn_mem m I)
    have hopen := eventually_witnessesDistLe_of_limitRealization L D hC hγ0 hl0.le hlγ hz hρ'0 hρ'1 hs₀ N
      (fun α => hbd (Rz α) _ (Rz α).iso.1) (fun α => hbd (Rz α) _ (Rz α).iso.2)
      (fun α => (hcnt (Rz α) _ (Rz α).iso.1).ge) (fun α => (hcnt (Rz α) _ (Rz α).iso.2).ge)
      (key (D.limitRealization hC hl0.le hz) _ (D.limitRealization hC hl0.le hz).iso.1).2.1
      (key (D.limitRealization hC hl0.le hz) _ (D.limitRealization hC hl0.le hz).iso.2).2.1
      M b f hfs hfb hmap hc12 hw
    exact Filter.mem_of_superset hopen fun α hα => (hAiff α).2 (hgap _ _ hα)

end Desingularization.SemistableReduction.UniversalPolydiscs
