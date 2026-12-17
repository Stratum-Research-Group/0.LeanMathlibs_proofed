import Desingularization.SemistableReduction.TaylorPolydiscs.OrthonormalTaylorSums
import Desingularization.SemistableReduction.TaylorPolydiscs.NormOrthonormal
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

theorem exists_orthonormal_family_of_bounded (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (O : Subalgebra P (MvPowerSeries (Fin m) P)) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (Em : Type u) [NormedField Em] [IsUltrametricDist Em] (ψ : O →+* Em)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) P))
    (V : Submodule P (MvPowerSeries (Fin m) P)) (hVatt : ∀ x ∈ V, ∃ I, ‖coeff I x‖ = Desingularization.NonarchimedeanAnalysis.supNorm x)
    {r : ℕ} (w : Fin r → MvPowerSeries (Fin m) P) (hwV : ∀ s, w s ∈ V) (hwb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w s)) :
    ∃ (d : ℕ) (y : Fin d → MvPowerSeries (Fin m) P) (D : Fin r → Fin d → P),
      (∀ b, y b ∈ V) ∧ (∀ b J, ‖coeff J (y b)‖ ≤ 1) ∧
      (∀ (c : Fin d → P) b, ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • y b')‖) ∧
      ∀ s, w s = ∑ b, D s b • y b := by
  classical
  letI : Algebra P Em := (ψ.comp (algebraMap P O)).toAlgebra
  have hAlg : ∀ c : P, algebraMap P Em c = ψ (algebraMap P O c) := fun c => rfl
  have hE : ∀ c : P, ‖algebraMap P Em c‖ = ‖c‖ := by
    intro c; rw [hAlg, hψ]
    have : ((algebraMap P O c : O) : MvPowerSeries (Fin m) P) = C c := by
      rw [Subalgebra.coe_algebraMap, MvPowerSeries.algebraMap_apply]; rfl
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  let ψL : O →ₗ[P] Em :=
    { toFun := ψ
      map_add' := map_add ψ
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, hAlg] }
  have hψinj : Function.Injective ψ := by
    intro f g hfg
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm ((f - g : O) : MvPowerSeries (Fin m) P) = 0 := by
      rw [← hψ, map_sub, hfg, sub_self, norm_zero]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((f - g : O) : MvPowerSeries (Fin m) P) := (hO _).1 (f - g).2
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h1
    exact sub_eq_zero.1 (Subtype.ext (by simpa using this))
  let wO : Fin r → O := fun s => ⟨w s, (hO _).2 (hwb s)⟩
  let yE : Fin r → Em := fun s => ψ (wO s)
  have hu0 : ProjectiveTensorNorm.IsNormOrthonormal (P := P) (Fin.elim0 : Fin 0 → Em) :=
    ⟨fun i => i.elim0, fun c i => i.elim0⟩
  obtain ⟨b, wE, hOrth, hy, hws⟩ := ProjectiveTensorNorm.exists_isNormOrthonormal_extension_span hE hsph hon (Fin.elim0 : Fin 0 → Em) hu0 r yE
  have hpull : ∀ q, ∃ z : O, z ∈ Submodule.span P (Set.range wO) ∧ ψ z = wE q := by
    intro q
    have h1 : wE q ∈ Submodule.span P (ψL '' Set.range wO) := by
      refine Submodule.span_mono ?_ (hws q)
      rintro x (⟨i, _⟩ | ⟨s, rfl⟩)
      · exact i.elim0
      · exact ⟨wO s, ⟨s, rfl⟩, rfl⟩
    have h2 : wE q ∈ Submodule.map ψL (Submodule.span P (Set.range wO)) := by
      refine (Submodule.span_le.2 ?_) h1
      rintro x ⟨z, hz, rfl⟩
      exact ⟨z, Submodule.subset_span hz, rfl⟩
    obtain ⟨z, hz, hz'⟩ := h2
    exact ⟨z, hz, hz'⟩
  choose z hzspan hzψ using hpull
  have hspan : ∀ x ∈ Submodule.span P (Set.range wO), ((x : O) : MvPowerSeries (Fin m) P) ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hwV s
    | zero => exact V.zero_mem
    | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact V.add_mem hx hy
    | smul c x _ hx => rw [Subalgebra.coe_smul]; exact V.smul_mem c hx
  have hsumE : ∀ c : Fin b → P, ψ (∑ q, c q • z q) = ∑ q, c q • wE q := by
    intro c
    have := map_sum ψL (fun q => c q • z q) Finset.univ
    simp only [map_smul] at this
    have e1 : ∀ q, ψL (z q) = wE q := hzψ
    simp only [e1] at this
    exact this
  have hcoe : ∀ c : Fin b → P, ((∑ q, c q • z q : O) : MvPowerSeries (Fin m) P) =
      ∑ q, c q • ((z q : O) : MvPowerSeries (Fin m) P) := by
    intro c; simp [Subalgebra.coe_smul]
  have hD : ∀ s, ∃ Ds : Fin b → P, w s = ∑ q, Ds q • ((z q : O) : MvPowerSeries (Fin m) P) := by
    intro s
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun P).1 (hy s)
    refine ⟨fun q => cc (Sum.inr q), ?_⟩
    have h1 : ψ (wO s) = ψ (∑ q, cc (Sum.inr q) • z q) := by
      rw [hsumE]
      show yE s = _
      rw [← hcc, Fintype.sum_sum_type]
      simp
    have h2 := hψinj h1
    have := congrArg (fun x : O => (x : MvPowerSeries (Fin m) P)) h2
    simpa [wO, hcoe] using this
  choose D hD using hD
  refine ⟨b, fun q => (z q : MvPowerSeries (Fin m) P), D, fun q => hspan _ (hzspan q),
    fun q J => ?_, fun c q => ?_, fun s => ?_⟩
  · have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((z q : O) : MvPowerSeries (Fin m) P) := (hO _).1 (z q).2
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans ?_
    rw [← hψ, hzψ]
    exact hOrth.1 (Sum.inr q)
  · have h1 := hOrth.2 (Sum.elim (fun _ => 0) c) (Sum.inr q)
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      Sum.elim_inr] at h1
    rw [← hsumE, hψ, hcoe] at h1
    obtain ⟨I, hI⟩ := hVatt _ (V.sum_mem fun q' _ => V.smul_mem _ (hspan _ (hzspan q')))
    exact ⟨I, h1.trans hI.ge⟩
  · exact hD s

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
