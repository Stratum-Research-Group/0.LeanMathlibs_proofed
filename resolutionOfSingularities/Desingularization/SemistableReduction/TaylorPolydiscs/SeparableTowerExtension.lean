import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierTowerDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierEvaluation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

theorem isClosed_of_finiteDimensional {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1)
    (F : IntermediateField K H) [FiniteDimensional K F] : IsClosed (F : Set H) := by
  have : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨c, hcK, hc0, hc1⟩ := hK1
  letI : NontriviallyNormedField K :=
    { (inferInstance : NormedField K) with
      non_trivial := ⟨(⟨c, hcK⟩ : K)⁻¹, by
        rw [norm_inv]; exact (one_lt_inv₀ hc0).2 hc1⟩ }
  letI : NormedSpace K H :=
    { (inferInstance : Module K H) with
      norm_smul_le := fun a x => by rw [Algebra.smul_def, norm_mul]; rfl }
  have : FiniteDimensional K (Subalgebra.toSubmodule F.toSubalgebra) := ‹FiniteDimensional K F›
  exact Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule F.toSubalgebra)

open IntermediateField Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierFibers in
theorem exists_separable_extension_of_tower_eval_mem_separable {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (K : Subfield H) (hK : IsClosed (K : Set H))
    (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1) (hιK : ∀ a, ι a ∈ K)
    {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : IsArtinSchreierTower p r W) :
    ∀ (L : IntermediateField K H), FiniteDimensional K L → Algebra.IsSeparable K L →
      ∀ e : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m)) ∈ L) →
      ∃ F : IntermediateField K H, FiniteDimensional K F ∧ Algebra.IsSeparable K F ∧
        IsClosed (F : Set H) ∧ ∀ m, e m ∈ F := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction hW with
  | base v hv =>
    intro L hLf hLs e he hz
    have hLc := isClosed_of_finiteDimensional K hK hK1 L
    exact ⟨L, hLf, hLs, hLc, mem_of_evalAt_autFixingOrigin_mem ι hι L.toSubfield hLc
      (fun a => L.algebraMap_mem ⟨ι a, hιK a⟩) hv he hz⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro L hLf hLs e he hz
    have hwA := integralWithZeroConstantCoeff_of_isArtinSchreierTower (p := p) (by omega) hw
    set y : Fin j → H := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (w m)) with hy
    have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenPolydisc_evalAt (integralWithZeroConstantCoeff_map ι hι hwA) he
    have hz' : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (artinSchreierMap p a (ι π) y) (map ι (v m)) ∈ L.toSubfield := fun m => by
      have h := evalAt_map_subst_artinSchreierSubst hι (p := p) (by omega) hwA a hπ1.le (integralWithZeroConstantCoeff_of_isAutFixingOrigin hv) he m
      rw [← h]; exact hz m
    have hLc := isClosed_of_finiteDimensional K hK hK1 L
    have hxL := mem_of_evalAt_autFixingOrigin_mem ι hι L.toSubfield hLc (fun a => L.algebraMap_mem ⟨ι a, hιK a⟩) hv
      (inOpenPolydisc_artinSchreierMap hp2 (by rw [hι]; exact hπ1) hyD) hz'
    have : CharP L p := (algebraMap L H).charP (algebraMap L H).injective p
    have hπL : ι π ∈ L := L.algebraMap_mem ⟨ι π, hιK π⟩
    have hπL0 : (⟨ι π, hπL⟩ : L) ≠ 0 := by
      intro h0; apply hπ0
      have : ι π = 0 := congrArg Subtype.val h0
      rw [← norm_eq_zero, ← hι, this, norm_zero]
    set f := artinSchreierPoly p (⟨ι π, hπL⟩ : L) ⟨_, hxL a⟩ with hf
    have hfs : f.Separable := separable_artinSchreierPoly hπL0 _
    have hroot : Polynomial.aeval (y a) f = 0 := by
      simp [hf, artinSchreierPoly, artinSchreierMap]
    have hyL : IsSeparable L (y a) := by
      unfold IsSeparable
      exact hfs.of_dvd (minpoly.dvd _ _ hroot)
    have hyK : IsSeparable K (y a) := IsSeparable.of_algebra_isSeparable_of_isSeparable K hyL
    have h1 : FiniteDimensional K K⟮y a⟯ := adjoin.finiteDimensional hyK.isIntegral
    have h2 : Algebra.IsSeparable K K⟮y a⟯ := (isSeparable_adjoin_simple_iff_isSeparable K H).2 hyK
    refine ih (L ⊔ K⟮y a⟯) inferInstance inferInstance e he fun m => ?_
    show y m ∈ L ⊔ K⟮y a⟯
    rcases eq_or_ne m a with rfl | hm
    · exact le_sup_right (a := L) (mem_adjoin_simple_self K (y m))
    · have := hxL m
      simp only [artinSchreierMap, if_neg hm] at this
      exact le_sup_left (b := K⟮y a⟯) this

theorem exists_separable_extension_of_tower_eval_mem {j p : ℕ} [Fact p.Prime] {E H : Type u} [NormedField E] [IsUltrametricDist E]
    [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (ι : E →+* H) (hι : ∀ a, ‖ι a‖ = ‖a‖) (K : Subfield H) (hK : IsClosed (K : Set H))
    (hK1 : ∃ c ∈ K, 0 < ‖c‖ ∧ ‖c‖ < 1) (hιK : ∀ a, ι a ∈ K)
    (r : ℕ) (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) (hW : IsArtinSchreierTower p r W) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e)
    (hz : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (W m)) ∈ K) :
    ∃ F : IntermediateField K H, FiniteDimensional K F ∧ Algebra.IsSeparable K F ∧
      IsClosed (F : Set H) ∧ ∀ m, e m ∈ F := by
  have hsep : Algebra.IsSeparable K (⊥ : IntermediateField K H) :=
    (le_separableClosure_iff K H ⊥).1 bot_le
  exact exists_separable_extension_of_tower_eval_mem_separable ι hι K hK hK1 hιK hW ⊥ inferInstance hsep e he fun m =>
    IntermediateField.mem_bot.2 ⟨⟨_, hz m⟩, rfl⟩

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
