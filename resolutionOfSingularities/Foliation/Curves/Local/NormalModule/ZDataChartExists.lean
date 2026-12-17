import Foliation.Curves.Local.NormalModule.FramesOnDenseChart
import Foliation.Curves.Local.Derivations.ChartsOfSmallEta

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

open Classical in

theorem exists_chart_of_isValidDenseData (hS : S.IsStandard) (hOC : ExistsChartWithRequirements K F) (hB : TowerFieldsBasicFacts K F) (hD1 : ValueGroupAndRankBounds K F)
    {zd : BlockData Ω S.trdeg} (hzd : S.IsValidDenseData zd) : ∃ c : TowerChart F S.towerSnocDense, c.IsTowerChart ∧ c.lastBlockData = zd := by
  have hF : F.IsMonomialFrame := hS.standard.2
  have hT := hS.tower_maxThick.1
  have hTh := hS.tower_maxThick.2.1
  have hzd' : ∀ t, zd.center t ∈ S.towerTopField ∧ zd.radius t ∈ divisibleValueGroup K ∧
      ((zd.radius t : ℝ) : EReal) < addVal (S.denseBlock t - zd.center t) := hzd
  have hbase := isBaseField_L_of_isTower hF hT S.tower.numBlocks
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ S.towerTopField := fun γ hγ => hbase.2.1 (hB.1 γ hγ)
  have hNg : ∀ l, |addValReal (zd.center l)| ∈ divisibleValueGroup K := fun l => abs_mem_divisibleValueGroup (addValReal_mem_divisibleValueGroup hD1 _)
  have hNa : ∀ l, F.valuePow (|addValReal (zd.center l)|) * zd.center l ∈ normLeOneIn S.towerTopField := by
    intro l
    refine ⟨S.towerTopField.mul_mem (hxLJ _ (hNg l)) (hzd' l).1, norm_le_one_of_nu_nonneg ?_⟩
    rw [nu_mul, nu_xpow_eq_real_coe hF (hNg l)]
    by_cases h0 : zd.center l = 0
    · rw [h0, nu_zero, EReal.coe_add_top]; exact le_top
    rw [nu_eq_neg_log_norm h0, ← EReal.coe_add]
    refine EReal.coe_nonneg.2 ?_
    have := neg_abs_le (addValReal (zd.center l))
    unfold addValReal at this ⊢
    linarith
  let Req : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun j _ =>
    if j = S.tower.numBlocks then Finset.univ.image (fun l => F.valuePow (|addValReal (zd.center l)|) * zd.center l) else ∅
  let E : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun j _ =>
    if j = 0 then Finset.univ.image zd.radius ∪ Finset.univ.image (fun l => |addValReal (zd.center l)|) else ∅
  let Ep : ℕ → (S.tower.Index → Ω × ℝ) → Finset ℝ := fun _ _ => ∅
  let cs : ℕ → (S.tower.Index → Ω × ℝ) → Finset Ω := fun _ _ => ∅
  let Adm : (b : Fin S.tower.numBlocks) → (S.tower.Index → Ω × ℝ) → Set (BlockData Ω (S.tower.blockLen b)) := fun b _ =>
    {db | IsBlockData K (S.tower.stageField F b) (S.tower.generator b) db}
  have hReq : ∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (S.tower.stageField F j) := by
    intro j d x hx
    simp only [Req, Finset.mem_coe] at hx
    split_ifs at hx with hj
    · subst hj
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact hNa l
    · simp at hx
  have hE : ∀ j d, ∀ x ∈ E j d, x ∈ divisibleValueGroup K := by
    intro j d x hx
    simp only [E] at hx
    split_ifs at hx with hj
    · rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx; exact (hzd' l).2.1
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx; exact hNg l
    · simp at hx
  have hfine : ∀ (b : Fin S.tower.numBlocks) d (g0 rho0 : ℝ), 0 < g0 →
      ∃ db ∈ Adm b d, IsFineForThresholds (S.tower.stageField F b) (S.tower.generator b) db g0 rho0 := by
    intro b d g0 rho0 hg0
    have hthick : ∀ t, breadth (S.tower.stageField F b) (S.tower.generator b t) ≠ ⊤ := fun t => hTh ⟨b, t⟩
    choose a ha ρ hρ h1 h2 using fun t =>
      exists_approx_with_small_breadth_gap hS.standard.1.2.2 (S.tower.stageField F b) (S.tower.generator b t) (hthick t) hg0
    exact ⟨⟨a, ρ⟩, fun t => ⟨ha t, hρ t, h1 t⟩, fun t => ⟨fun _ => h2 t, fun h => absurd h (hthick t)⟩⟩
  obtain ⟨c0, hc0, -, hmet⟩ := hOC S.tower hT Req E Ep cs Adm
    (fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) hReq hE
    (by intro j d x hx; simp [Ep] at hx) (by intro j d x hx; simp [cs] at hx)
    (fun b _ _ _ => rfl) (fun b d db h => h) hfine
  refine ⟨snocChart (z := S.denseBlock) c0 zd, ?_, snocChart_lastBlockData c0 zd⟩
  rw [TowerChart.isChart_snoc_iff, snocChart_restrict, snocChart_lastBlockData]
  have hm0 := (hmet 0 (Nat.zero_le _)).2.1
  have hmJ := (hmet S.tower.numBlocks le_rfl).1
  refine ⟨hc0, hzd, fun t => hm0 _ ?_, fun t => ?_⟩
  · show zd.radius t ∈ (if (0 : ℕ) = 0 then _ else _)
    rw [if_pos rfl]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  · refine chart_mem_Rx_of_xpow_mul_mem c0 hF hc0.isBaseChart (γ := |addValReal (zd.center t)|) (hm0 _ ?_) (hmJ ?_)
    · show _ ∈ (if (0 : ℕ) = 0 then _ else _)
      rw [if_pos rfl]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun l => |addValReal (zd.center l)|) (Finset.mem_univ t))
    · rw [Finset.mem_coe]; show _ ∈ (if S.tower.numBlocks = S.tower.numBlocks then _ else _)
      rw [if_pos rfl]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)

end DenseBlockData

end Foliation.Curves.Local.NormalModule
