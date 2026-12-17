import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MuPowerGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_hasWeight_of_mem_component (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) (hc : IsCubeInOneVariable A B i μ N)
    (L : Fin B.j → ℤ) (x : B.K) (hx : x ∈ B.F.G.pc L) : ∃ e : ℤ, HasWeight i μ e x := by
  classical
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hμ0 : μ ≠ 0 := ne_zero_of_transcendental i μ hμ
  obtain ⟨σ, hσ⟩ := hc.wt
  set b0 : Fin B.j := σ.symm (Sum.inr ()) with hb0
  let V : (Fin B.j → ℤ) → Submodule k B.K := fun M => B.F.G.pc M ⊓ muPowerPiece i μ (M b0)
  have hVmul : ∀ M M' x y, x ∈ V M → y ∈ V M' → x * y ∈ V (M + M') := fun M M' x y hx hy =>
    ⟨B.F.G.mul M M' x y hx.1 hy.1, mul_mem_muPowerPiece_add i μ hμ0 _ _ x y hx.2 hy.2⟩
  have hV1 : (1 : B.K) ∈ V 0 := ⟨B.F.G.one, one_mem_muPowerPiece_zero i μ⟩
  have gens : ∀ l (e : ℤ) f, f ∈ A.F.G.pc l → i f * μ ^ e ∈ V (fun b => Sum.elim l (fun _ : Unit => e) (σ b)) := by
    intro l e f hf
    have h := hσ l (fun _ => e) f hf
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    refine ⟨h, (mem_muPowerPiece_iff i μ _ _).2 ⟨f, ?_⟩⟩
    simp [hb0]
  have hiW : ∀ c ∈ ⨆ l, A.F.G.pc l, i c ∈ ⨆ M, V M := by
    intro c hc
    induction hc using Submodule.iSup_induction' with
    | mem l c hc => exact Submodule.mem_iSup_of_mem _ (by simpa using gens l 0 c hc)
    | zero => simp
    | add c c' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  have hfr := exists_eq_div_iSup_of_adjoin_eq_top V hV1 hVmul _ hc.gen (by
    rintro _ (⟨g, rfl⟩ | ⟨_, rfl⟩)
    · obtain ⟨c, hc, d, hd, -, rfl⟩ := A.F.G.frac g
      rw [map_div₀]
      exact Subfield.div_mem _ (Subfield.subset_closure (hiW c hc)) (Subfield.subset_closure (hiW d hd))
    · exact Subfield.subset_closure (Submodule.mem_iSup_of_mem _ (by simpa using gens 0 1 1 A.F.G.one)))
  obtain ⟨y, hy, z, hz, hz0, hxyz⟩ := hfr x
  have hxz : x * z = y := by rw [hxyz, div_mul_cancel₀ _ hz0]
  obtain ⟨zf, hzf, hzs⟩ := (Submodule.mem_iSup_iff_exists_finsupp V z).1 hz
  obtain ⟨yf, hyf, hys⟩ := (Submodule.mem_iSup_iff_exists_finsupp V y).1 hy
  let u : Finset (Fin B.j → ℤ) := zf.support ∪ yf.support.image (fun N => N - L)
  have hw : ∀ M ∈ u, x * zf M - yf (L + M) ∈ B.F.G.pc (L + M) := fun M _ =>
    Submodule.sub_mem _ (B.F.G.mul L M x _ hx (hzf M).1) (hyf (L + M)).1
  have hzu : ∑ M ∈ u, zf M = z := by
    rw [← hzs, Finsupp.sum]
    symm
    refine Finset.sum_subset Finset.subset_union_left (fun M _ hM => ?_)
    simpa using hM
  have hyu : ∑ M ∈ u, yf (L + M) = y := by
    rw [← hys, Finsupp.sum]
    have h1 : ∑ M ∈ yf.support.image (fun N => N - L), yf (L + M) = ∑ N ∈ yf.support, yf N := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      exact Finset.sum_congr rfl (fun N _ => by rw [add_sub_cancel])
    rw [← h1]
    symm
    refine Finset.sum_subset Finset.subset_union_right (fun M _ hM => ?_)
    by_contra hne
    apply hM
    refine Finset.mem_image.2 ⟨L + M, Finsupp.mem_support_iff.2 hne, by simp⟩
  have hsum : ∑ M ∈ u, (x * zf M - yf (L + M)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzu, hyu, hxz, sub_self]
  have hind := eq_zero_of_iSupIndep_of_sum_eq_zero (p := fun M => B.F.G.pc (L + M))
    (B.F.G.indep.comp (f := fun M => L + M) (add_right_injective L)) u _ hw hsum
  obtain ⟨M0, hM0⟩ : zf.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
    apply hz0
    rw [← hzs, hne, Finsupp.sum_zero_index]
  have hzM0 : zf M0 ≠ 0 := Finsupp.mem_support_iff.1 hM0
  have heq : x * zf M0 = yf (L + M0) := sub_eq_zero.1 (hind M0 (Finset.mem_union_left _ hM0))
  have h1 : x * zf M0 ∈ muPowerPiece i μ ((L + M0) b0) := heq ▸ (hyf (L + M0)).2
  have h2 := inv_mem_muPowerPiece_neg i μ _ _ (hzf M0).2
  have h3 := mul_mem_muPowerPiece_add i μ hμ0 _ _ _ _ h1 h2
  rw [mul_assoc, mul_inv_cancel₀ hzM0, mul_one] at h3
  have he : (L + M0) b0 + -M0 b0 = L b0 := by simp
  rw [he, mem_muPowerPiece_iff] at h3
  exact ⟨_, h3⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MuPowerGradings
