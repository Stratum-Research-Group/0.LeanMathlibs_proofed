import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Invariant.Transport
import LargeCharacteristic.Invariant.Attainment
import LargeCharacteristic.Invariant.Scaling
import LargeCharacteristic.Invariant.Descent
import LargeCharacteristic.Invariant.Hyperplane
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Foundations.SeparableGaugeSummary

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

universe u

variable {p N : ℕ} [Fact p.Prime] {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharP k p]
  (F : MonicSystem (MvPowerSeries σ k) ι)

theorem inv_map_le {k' : Type*} [Field k'] (j : k →+* k') (g : Gauge N) :
    (F.map (MvPowerSeries.map (σ := σ) j)).inv g ≤ F.inv g := by
  refine le_iInf₂ fun c v => le_iInf fun h => ?_
  obtain ⟨v', -, hw, -, h'⟩ := F.transport_admissible_map j h
  refine ((F.map (MvPowerSeries.map (σ := σ) j)).inv_le g h').trans ?_
  rw [hw]

omit [Fact p.Prime] [CharP k p] in

theorem inv_map_ringEquiv {σ' k' : Type*} [Fintype σ'] [Field k']
    (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k') (e : σ ≃ σ') (g : Gauge N) :
    (F.map α.toRingHom).inv g = F.inv g := by
  apply le_antisymm
  · refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := F.transport_admissible_ringEquiv α e h
    refine ((F.map α.toRingHom).inv_le g h').trans ?_
    rw [hw, show (fun s' => v.w (e.symm s')) = v.w ∘ e.symm from rfl, g.psi_comp_equiv]
  · refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := (F.map α.toRingHom).transport_admissible_ringEquiv α.symm e.symm h
    rw [map_map, RingEquiv.symm_toRingHom_comp_toRingHom, map_id] at h'
    refine (F.inv_le g h').trans ?_
    rw [hw, show (fun s' => v.w (e.symm.symm s')) = v.w ∘ e.symm.symm from rfl,
      g.psi_comp_equiv]

omit [Fact p.Prime] [CharP k p] in

theorem IsOptimal.map_ringEquiv {σ' k' : Type*} [Fintype σ'] [Field k']
    (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k') (e : σ ≃ σ') (g : Gauge N)
    {c : ι → MvPowerSeries σ k} {v : Centre σ k} (h : F.IsOptimal g c v) :
    ∃ v' : Centre σ' k', (F.map α.toRingHom).IsOptimal g (fun i => α (c i)) v' ∧
      ∀ a, v'.ideal a = (v.ideal a).map α.toRingHom := by
  obtain ⟨v', -, hw, hI, h'⟩ := F.transport_admissible_ringEquiv α e h.1
  exact ⟨v', ⟨h', by rw [hw, show (fun s' => v.w (e.symm s')) = v.w ∘ e.symm from rfl, g.psi_comp_equiv, h.2,
      F.inv_map_ringEquiv α e g]⟩, hI⟩

omit [Fact p.Prime] [CharP k p] in
private theorem map_standard_eq {Ω : Type*} [Field Ω] (j : k →+* Ω) (w : σ → ℝ)
    (hw : ∀ s, 0 ≤ w s) (v' : Centre σ Ω)
    (hY : v'.Y = fun s => MvPowerSeries.map j ((Centre.standard (k := k) w hw).Y s))
    (hw' : v'.w = (Centre.standard (k := k) w hw).w) : v' = Centre.standard w hw := by
  obtain ⟨Y, w', hP, hn⟩ := v'
  simp only [Centre.standard] at hY hw'
  subst hY hw'
  simp [Centre.standard, MvPowerSeries.map_X]

variable [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
include hg hσ

theorem inv_map_of_isSaturatedField {Ω : Type u} [Field Ω] [CharP Ω p] (j : k →+* Ω)
    (hj : IsPSeparable p j) (hΩ : IsSaturatedField Ω) :
    (F.map (MvPowerSeries.map (σ := σ) j)).inv g = F.inv g := by
  refine le_antisymm (F.inv_map_le j g) ?_
  by_cases htop : (F.map (MvPowerSeries.map (σ := σ) j)).inv g = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨c, v, hopt⟩ := (F.map (MvPowerSeries.map (σ := σ) j)).attain_exists_isOptimal hΩ g hσ htop
  obtain ⟨c', v', hadm, hw, -, -⟩ := F.descent_exists_admissible j hj hΩ g hg hσ hopt
  calc F.inv g ≤ ENNReal.ofReal (g.psi v'.w) := F.inv_le g hadm
    _ = (F.map (MvPowerSeries.map (σ := σ) j)).inv g := by rw [hw, hopt.2]

theorem exists_isOptimal (hinv : F.inv g ≠ ⊤) :
    ∃ (c : ι → MvPowerSeries σ k) (v : Centre σ k), F.IsOptimal g c v := by
  obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
  have heq := F.inv_map_of_isSaturatedField g hg hσ j hj hΩ
  have htop : (F.map (MvPowerSeries.map (σ := σ) j)).inv g ≠ ⊤ := heq ▸ hinv
  obtain ⟨c, v, hopt⟩ := (F.map (MvPowerSeries.map (σ := σ) j)).attain_exists_isOptimal hΩ g hσ htop
  obtain ⟨c', v', hadm, hw, -, -⟩ := F.descent_exists_admissible j hj hΩ g hg hσ hopt
  exact ⟨c', v', hadm, by rw [hw, hopt.2, heq]⟩

omit hg in

theorem IsOptimal.weights_rational {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.IsOptimal g c v) (s : σ) : ∃ q : ℚ, v.w s = q :=
  F.attain_weights_rational g hσ h s

theorem IsOptimal.map_of_isSaturatedField {Ω : Type u} [Field Ω] [CharP Ω p] (j : k →+* Ω)
    (hj : IsPSeparable p j) (hΩ : IsSaturatedField Ω) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (h : F.IsOptimal g c v) :
    ∃ v' : Centre σ Ω, v'.Y = (fun s => MvPowerSeries.map j (v.Y s)) ∧ v'.w = v.w ∧
      (∀ a, v'.ideal a = (v.ideal a).map (MvPowerSeries.map (σ := σ) j)) ∧
      (F.map (MvPowerSeries.map (σ := σ) j)).IsOptimal g (fun i => MvPowerSeries.map j (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := F.transport_admissible_map j h.1
  exact ⟨v', hY, hw, hI, h', by rw [hw, h.2, F.inv_map_of_isSaturatedField g hg hσ j hj hΩ]⟩

theorem IsOptimal.pairEquiv {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') : PairEquiv c v c' v' := by
  obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
  obtain ⟨V₁, -, -, hI₁, o₁⟩ := IsOptimal.map_of_isSaturatedField F g hg hσ j hj hΩ h
  obtain ⟨V₂, -, -, hI₂, o₂⟩ := IsOptimal.map_of_isSaturatedField F g hg hσ j hj hΩ h'
  have hu := (F.map (MvPowerSeries.map (σ := σ) j)).scaling_isOptimal_unique hΩ g hg hσ o₁ o₂
  refine ⟨fun a => ?_, fun i => ?_⟩
  · have ha := hu.1 a
    rw [hI₁, hI₂] at ha
    rw [← descent_comap_map_ideal j (v.ideal a), ha, descent_comap_map_ideal]
  · have hi := hu.2 i
    rw [hI₁] at hi
    rw [← descent_comap_map_ideal j (v.ideal 1), Ideal.mem_comap, map_sub]
    exact hi

theorem inv_map_of_isPSeparable {k' : Type u} [Field k'] [CharP k' p] (j : k →+* k')
    (hj : IsPSeparable p j) : (F.map (MvPowerSeries.map (σ := σ) j)).inv g = F.inv g := by
  obtain ⟨Ω, _, _, j', hj', hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k'
  have h₁ := (F.map (MvPowerSeries.map (σ := σ) j)).inv_map_of_isSaturatedField g hg hσ j' hj' hΩ
  have h₂ := F.inv_map_of_isSaturatedField g hg hσ (j'.comp j) (hj.comp hj') hΩ
  rw [map_map, ← MvPowerSeries.map_comp] at h₁
  rw [← h₁, h₂]

theorem IsOptimal.map_of_isPSeparable {k' : Type u} [Field k'] [CharP k' p] (j : k →+* k')
    (hj : IsPSeparable p j) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (h : F.IsOptimal g c v) :
    ∃ v' : Centre σ k', v'.Y = (fun s => MvPowerSeries.map j (v.Y s)) ∧ v'.w = v.w ∧
      (∀ a, v'.ideal a = (v.ideal a).map (MvPowerSeries.map (σ := σ) j)) ∧
      (F.map (MvPowerSeries.map (σ := σ) j)).IsOptimal g (fun i => MvPowerSeries.map j (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := F.transport_admissible_map j h.1
  exact ⟨v', hY, hw, hI, h', by rw [hw, h.2, F.inv_map_of_isPSeparable g hg hσ j hj]⟩

theorem inv_extendVar (hσ₁ : Fintype.card σ + 1 ≤ N) :
    (F.map (extendVar σ k).toRingHom).inv g = F.inv g := by
  apply le_antisymm
  · refine le_iInf₂ fun c v => le_iInf fun h => ?_
    obtain ⟨v', -, hw, -, h'⟩ := F.transport_admissible_extendVar h
    refine ((F.map (extendVar σ k).toRingHom).inv_le g h').trans ?_
    rw [hw, transport_psi_option_zero g hσ₁]
  · obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
    have hσ' : Fintype.card (Option σ) ≤ N := by rw [Fintype.card_option]; exact hσ₁
    have h₁ := F.inv_map_of_isSaturatedField g hg hσ j hj hΩ
    have h₂ := (F.map (extendVar σ k).toRingHom).inv_map_of_isSaturatedField g hg hσ' j hj hΩ
    have h₃ := (F.map (MvPowerSeries.map (σ := σ) j)).scaling_inv_le_inv_extendVar hΩ g hg hσ₁
    rw [map_map, ← transport_extendVar_map_comm, ← map_map, h₁, h₂] at h₃
    exact h₃

theorem IsOptimal.extendVar (hσ₁ : Fintype.card σ + 1 ≤ N) {c : ι → MvPowerSeries σ k}
    {v : Centre σ k} (h : F.IsOptimal g c v) :
    ∃ v' : Centre (Option σ) k,
      v'.Y = (fun o => o.elim (MvPowerSeries.X none) fun s => extendVar σ k (v.Y s)) ∧
      v'.w = (fun o => o.elim 0 v.w) ∧
      (∀ a, v'.ideal a = (v.ideal a).map (extendVar σ k).toRingHom) ∧
      (F.map (extendVar σ k).toRingHom).IsOptimal g (fun i => extendVar σ k (c i)) v' := by
  obtain ⟨v', hY, hw, hI, h'⟩ := F.transport_admissible_extendVar h.1
  exact ⟨v', hY, hw, hI, h', by
    rw [hw, transport_psi_option_zero g hσ₁, h.2, F.inv_extendVar g hg hσ hσ₁]⟩

theorem inv_initialSystem_le (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hrat : ∀ s, ∃ q : ℚ, w s = q)
    (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
  obtain ⟨v', hY, hw', -, hadm'⟩ := F.transport_admissible_map j hadm
  rw [map_standard_eq j w hw v' hY hw'] at hadm'
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hadm'
  have h₁ := (F.initialSystem w).inv_map_of_isSaturatedField g hg hσ j hj hΩ
  rw [transport_initialSystem_map] at h₁
  rw [← h₁, ← F.inv_map_of_isSaturatedField g hg hσ j hj hΩ]
  exact (F.map (MvPowerSeries.map (σ := σ) j)).scaling_inv_initialSystem_le hΩ g hg hσ w hw hrat
    hadm'

theorem inv_initialSystem (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
  obtain ⟨v', hY, hw', -, hopt'⟩ := IsOptimal.map_of_isSaturatedField F g hg hσ j hj hΩ hopt
  rw [map_standard_eq j w hw v' hY hw'] at hopt'
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hopt'
  have h₁ := (F.initialSystem w).inv_map_of_isSaturatedField g hg hσ j hj hΩ
  rw [transport_initialSystem_map] at h₁
  rw [← h₁, (F.map (MvPowerSeries.map (σ := σ) j)).scaling_inv_initialSystem_eq hΩ g hg hσ w hw
    hopt', F.inv_map_of_isSaturatedField g hg hσ j hj hΩ]

theorem IsOptimal.initialSystem (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).IsOptimal g 0 (Centre.standard w hw) := by
  obtain ⟨Ω, _, _, j, hj, hΩ⟩ := exists_isPSeparable_isSaturatedField (p := p) k
  obtain ⟨v', hY, hw', hI, hopt'⟩ := IsOptimal.map_of_isSaturatedField F g hg hσ j hj hΩ hopt
  have hv := map_standard_eq j w hw v' hY hw'
  rw [hv] at hopt' hI
  have hc : (fun i => MvPowerSeries.map j ((0 : ι → MvPowerSeries σ k) i)) = 0 := by
    funext i
    simp
  rw [hc] at hopt'
  have hΩopt := (F.map (MvPowerSeries.map (σ := σ) j)).scaling_initialSystem_isOptimal hΩ g hg hσ
    w hw hopt'
  rw [← transport_initialSystem_map] at hΩopt
  refine ⟨⟨hopt.1.1, fun i l hl1 hl => ?_⟩, ?_⟩
  · have hm := hΩopt.1.2 i l hl1 hl
    rw [hI] at hm
    rw [← descent_comap_map_ideal j ((Centre.standard w hw).ideal l), Ideal.mem_comap]
    simpa [Polynomial.coeff_map] using hm
  · rw [F.inv_initialSystem g hg hσ w hw hopt]
    exact hopt.2

theorem inv_map_hyperplane_le {τ : Type*} [Fintype τ]
    (π : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (hπ : Function.Surjective π)
    (h : MvPowerSeries σ k) (hker : RingHom.ker π = Ideal.span {h}) (hlin : linearPart h ≠ 0)
    (hcard : Fintype.card τ + 1 = Fintype.card σ) :
    (F.map π.toRingHom).inv g ≤ F.inv g := by
  refine le_iInf₂ fun c v => le_iInf fun had => ?_
  obtain ⟨v', had', hlt⟩ := F.hyperplane_restrict g hg hσ π hπ h hker hlin hcard had
  refine ((F.map π.toRingHom).inv_le g had').trans (ENNReal.ofReal_le_ofReal ?_)
  rcases hlt with hlt | ⟨heq, -, -⟩
  · exact hlt.le
  · exact heq.le

theorem IsOptimal.hyperplane {τ : Type*} [Fintype τ]
    (π : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k) (hπ : Function.Surjective π)
    (h : MvPowerSeries σ k) (hker : RingHom.ker π = Ideal.span {h}) (hlin : linearPart h ≠ 0)
    (hcard : Fintype.card τ + 1 = Fintype.card σ) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (hopt : F.IsOptimal g c v) (heq : (F.map π.toRingHom).inv g = F.inv g) :
    LinearIndependent k (Option.elim' (linearPart h) (fun s : v.plusIndices => linearPart (v.Y s))) ∧
      ∃ v' : Centre τ k, (F.map π.toRingHom).IsOptimal g (fun i => π (c i)) v' ∧
        ∀ a, v'.ideal a = (v.ideal a).map π.toRingHom := by
  obtain ⟨v', had', hlt⟩ := F.hyperplane_restrict g hg hσ π hπ h hker hlin hcard hopt.1
  rcases hlt with hlt | ⟨hpsi, hI, hli⟩
  · exfalso
    have h0 : 0 ≤ g.psi v'.w := g.psi_nonneg v'.nonneg
    have hlt' : (F.map π.toRingHom).inv g < F.inv g :=
      calc (F.map π.toRingHom).inv g ≤ ENNReal.ofReal (g.psi v'.w) :=
            (F.map π.toRingHom).inv_le g had'
        _ < ENNReal.ofReal (g.psi v.w) := (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt hlt)).2 hlt
        _ = F.inv g := hopt.2
    exact hlt'.ne heq
  · exact ⟨hli, v', ⟨had', by rw [hpsi, hopt.2, heq]⟩, hI⟩

end MonicSystem

end LargeCharacteristic

end
