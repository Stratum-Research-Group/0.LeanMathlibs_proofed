import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTube
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.IdealSupNorms
open NNReal Pointwise

universe u

section

section
variable {Rg : Type*} [CommRing Rg]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm (μ : Rg → ℝ≥0) (I : Ideal Rg) : ℝ := sSup ((fun x => (μ x : ℝ)) '' (I : Set Rg))

variable (μ : Rg → ℝ≥0) (hmul : ∀ x y, μ (x * y) = μ x * μ y) (hadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y))
  (hle : ∀ x, μ x ≤ 1) (h0 : μ 0 = 0)
include hmul hadd hle h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.le_finsetSup_of_mem_span (G : Finset Rg) {x : Rg} (hx : x ∈ Ideal.span (G : Set Rg)) : μ x ≤ G.sup μ := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := μ) hx
  | zero => rw [h0]; exact zero_le
  | add x y _ _ hx hy => exact (hadd _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, hmul]
    exact (mul_le_of_le_one_left zero_le (hle _)).trans hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span (G : Finset Rg) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (Ideal.span (G : Set Rg)) = ((G.sup μ : ℝ≥0) : ℝ) := by
  classical
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · rcases G.eq_empty_or_nonempty with hG | hG
    · refine ⟨0, Ideal.zero_mem _, ?_⟩
      simp only [hG, Finset.sup_empty, h0]
      rfl
    · obtain ⟨g, hg, he⟩ := Finset.exists_mem_eq_sup G hG μ
      exact ⟨g, Ideal.subset_span hg, by simp only [he]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.le_finsetSup_of_mem_span μ hmul hadd hle h0 G hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.finsetSup_mul (G G' : Finset Rg) [DecidableEq Rg] :
    (G * G').sup μ = G.sup μ * G'.sup μ := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup (f := μ) ha) (Finset.le_sup (f := μ) hb)
  · rcases G.eq_empty_or_nonempty with hG | hG
    · simp [hG]
    rcases G'.eq_empty_or_nonempty with hG' | hG'
    · simp [hG']
    obtain ⟨a, ha, hea⟩ := Finset.exists_mem_eq_sup G hG μ
    obtain ⟨b, hb, heb⟩ := Finset.exists_mem_eq_sup G' hG' μ
    rw [hea, heb, ← hmul]
    exact Finset.le_sup (f := μ) (Finset.mul_mem_mul ha hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_mul {I J : Ideal Rg} (hI : I.FG) (hJ : J.FG) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (I * J) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ I * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ J := by
  classical
  obtain ⟨G, rfl⟩ := hI
  obtain ⟨G', rfl⟩ := hJ
  have hsp : Ideal.span (G : Set Rg) * Ideal.span (G' : Set Rg) = Ideal.span ((G * G' : Finset Rg) : Set Rg) := by
    rw [Ideal.span_mul_span', Finset.coe_mul]
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (Ideal.span (G : Set Rg) * Ideal.span (G' : Set Rg)) = _
  rw [hsp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.finsetSup_mul μ hmul hadd hle h0, NNReal.coe_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_top : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (⊤ : Ideal Rg) = ((({1} : Finset Rg).sup μ : ℝ≥0) : ℝ) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0]
  congr 1
  rw [Finset.coe_singleton, Ideal.span_singleton_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_pow {I : Ideal Rg} (hI : I.FG) (n : ℕ) (h1 : μ 1 = 1) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (I ^ n) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ I ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_top μ hmul hadd hle h0, Finset.sup_singleton, h1]
    rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_mul μ hmul hadd hle h0 (Submodule.FG.pow hI n) hI, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_sup_span_of_zero {I : Ideal Rg} (hI : I.FG) (e : Rg) (he : μ e = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ (I ⊔ Ideal.span {e}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm μ I := by
  classical
  obtain ⟨G, rfl⟩ := hI
  have : Ideal.span (G : Set Rg) ⊔ Ideal.span {e} = Ideal.span ((insert e G : Finset Rg) : Set Rg) := by
    rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
  rw [this, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.idealSupNorm_span μ hmul hadd hle h0, Finset.sup_insert, he]
  simp

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.iSup_mem_eq_finsetSup {α : Type*} (T : Finset α) (g : α → ℝ≥0) :
    (⨆ f ∈ T, (g f : ℝ)) = ((T.sup g : ℝ≥0) : ℝ) := by
  apply le_antisymm
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_le_of_nonneg T _ (NNReal.coe_nonneg _)
      (fun f hf => NNReal.coe_le_coe.2 (Finset.le_sup (f := g) hf))
  · rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT, Finset.sup_empty]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_nonneg _ _ (fun a => NNReal.coe_nonneg _)
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup T hT g
      rw [he]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_biSup_of_mem T (fun f => (g f : ℝ)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.uliftInt_ringHom_ext {B : Type*} [NonAssocSemiring B] (f g : ULift.{u} ℤ →+* B) : f = g := by
  have h := RingHom.ext_int (f.comp (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)
    (g.comp (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)
  ext x
  exact congrArg (fun h : ℤ →+* B => h x.down) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.localizedIntegers_ringHom_ext {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* B) : f = g :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.uliftInt_ringHom_ext _ _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRingNorms.IdealSupNorms
