import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.ResidueSubfield
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.AlgebraicResidueExtension

theorem chartExtendsTranscendentalResidue_of_isAlgClosed {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) :
    ChartExtendsTranscendentalResidue k Ω w := by
  classical
  intro l K' C s z r' c' x' y' R' hK' hR' hs hx' hy' hsI hxy hind hxv hr hs' hdim
  have hz1 : w z = 1 := by simpa using ResidueIndependence.valuation_eq_one hind (Fin.last _)
  have hz : w z ≤ 1 := hz1.le
  obtain ⟨B0, hB0, hRB⟩ := C.exists_isAffineModel_localRing_eq
  have hsz : ∀ a ∈ insert z s, w a ≤ 1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    exacts [hz, hs a ha]
  have hB := hB0.sup_adjoin hw (insert z s) hsz
  rw [Finset.coe_insert, ← hK'] at hB
  have hctr : localizationAtCenterSubalgebra w (B0 ⊔ Algebra.adjoin k (insert z (s : Set Ω))) = R' := by
    rw [hR', hRB, localizationAtCenterSubalgebra_sup_left]
  have hB1 : ∀ f ∈ C.R ⊔ Algebra.adjoin k (insert z (s : Set Ω)), w f ≤ 1 :=
    valuation_le_one_of_mem_sup_adjoin hw (fun f hf => C.valuation_le_one hf) (by
      intro a ha
      rcases ha with rfl | ha
      exacts [hz, hs a ha])
  have hle : ∀ f ∈ R', w f ≤ 1 := hR' ▸ valuation_le_one_of_mem_localizationAtCenterSubalgebra hB1
  have hRR : C.R ≤ R' := hR' ▸ (le_sup_left.trans (le_localizationAtCenterSubalgebra _))
  have hzR : z ∈ R' := hR' ▸ le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k (insert z (s : Set Ω)) ≤ _)
    (Algebra.subset_adjoin (Set.mem_insert _ _)))
  have hu : ∀ i, Sum.elim x' y' i ∈ R' ∧ w (Sum.elim x' y' i) < 1 := by
    rintro (i | j)
    exacts [hx' i, hy' j]
  have hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ C.R) → (∀ i, w (H.coeff i) < 1) →
      MemIdealSpan R' (Sum.elim x' y') (H.eval z) := fun H hH h1 =>
    eval_memIdealSpan_of_coeff_lt_one hRR hzR hxy (fun f hf h1 => C.memIdealSpan_params hf h1) hH h1
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_surjective_residue_algHom hw
  have hRv : C.R ≤ valuationSubalgebra hw := fun f hf => C.valuation_le_one hf
  have hR'v : R' ≤ valuationSubalgebra hw := fun f hf => hle f hf
  let Wv : Fin C.s → valuationSubalgebra hw := fun l => ⟨C.W l, hRv (C.W_mem l)⟩
  have e1 : Fin.snoc (α := fun _ => Ω) C.W z =
      fun l => ((Fin.snoc (α := fun _ => valuationSubalgebra hw) Wv ⟨z, hz⟩ l : valuationSubalgebra hw) : Ω) :=
    (Fin.comp_snoc Subtype.val Wv ⟨z, hz⟩).symm
  have e2 : (fun l => ρ (Fin.snoc (α := fun _ => valuationSubalgebra hw) Wv ⟨z, hz⟩ l)) =
      Fin.snoc (α := fun _ => κ) (fun l => ρ (Wv l)) (ρ ⟨z, hz⟩) := Fin.comp_snoc ρ Wv _
  have hsepC : ∀ f (hf : f ∈ C.R),
      IsSeparable (IntermediateField.adjoin k (Set.range fun l => ρ (Wv l))) (ρ ⟨f, hRv hf⟩) :=
    (residueSeparableOver_iff hw ρ hρ hRv Wv).1 C.res_sep
  have hind' : AlgebraicIndependent k
      (Fin.snoc (α := fun _ => κ) (fun l => ρ (Wv l)) (ρ ⟨z, hz⟩)) := by
    rw [← e2, ← resIndep_iff_algebraicIndependent_residue hw ρ hρ, ← e1]
    exact hind
  have htr : ¬ IsAlgebraic (residueField ρ C.R) (ρ ⟨z, hz⟩) := by
    have h2 := ((algebraicIndependent_snoc_iff _ _).1 hind').2
    rw [← IntermediateField.transcendental_adjoin_iff] at h2
    refine fun ha => h2 (isAlgebraic_trans ?_ ?_ ha)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact residue_mem_residueField ρ hRv (C.W_mem l)
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := (mem_residueField_iff ρ hρ hRv C.localizationAtCenterSubalgebra_localRing).1 ha
      exact (hsepC f hf).isIntegral.isAlgebraic
  have hF : ∀ f (hf : f ∈ C.R), ρ ⟨f, hRv hf⟩ ∈ Set.range (algebraMap (residueField ρ C.R) κ) :=
    fun f hf => ⟨⟨_, residue_mem_residueField ρ hRv hf⟩, rfl⟩
  have hmax := memIdealSpan_of_lt_one_of_forall_eval hR' hB1 hu hsI (fun H hH h1 => by
    obtain ⟨q, hq, -, hq0⟩ := exists_aeval_residue_eq_zero_of_eval_lt_one ρ hρ hRv hF hz hH h1
    exact hsmall H hH (hq0 (by_contra fun hne => htr ⟨q, hne, hq⟩)))
  have hsep' : ResidueSeparableOver w R' (Fin.snoc (α := fun _ => Ω) C.W z) := by
    rw [e1, residueSeparableOver_iff hw ρ hρ hR'v]
    intro f hf
    have hEE : IntermediateField.adjoin k (Set.range fun l => ρ (Wv l)) ≤
        IntermediateField.adjoin k
          (Set.range fun l => ρ (Fin.snoc (α := fun _ => valuationSubalgebra hw) Wv ⟨z, hz⟩ l)) :=
      IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨l, rfl⟩
        exact ⟨Fin.castSucc l, by simp⟩)
    have hzE : ρ ⟨z, hz⟩ ∈
        IntermediateField.adjoin k
          (Set.range fun l => ρ (Fin.snoc (α := fun _ => valuationSubalgebra hw) Wv ⟨z, hz⟩ l)) :=
      IntermediateField.subset_adjoin _ _ ⟨Fin.last _, by simp⟩
    have := residue_mem_subfield ρ hρ (separableClosure _ κ).toSubfield hR' hB1 hu hsI hRv
      (fun f hf => mem_separableClosure_iff.2 (isSeparable_mono hEE (hsepC f hf))) hz
      (mem_separableClosure_iff.2 (isSeparable_algebraMap (⟨_, hzE⟩ :
        IntermediateField.adjoin k
          (Set.range fun l => ρ (Fin.snoc (α := fun _ => valuationSubalgebra hw) Wv ⟨z, hz⟩ l)))))
      hR'v hf
    exact mem_separableClosure_iff.1 this
  refine ⟨⟨r', c', C.s + 1, x', y', Fin.snoc (α := fun _ => Ω) C.W z, R',
    ⟨B0 ⊔ Algebra.adjoin k (insert z (s : Set Ω)), hB, by rw [← hctr]; rfl⟩, hx', hy', ?_, ?_, hxv,
    hind, hsep', hr, hs', hdim⟩, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, ⟨rfl, fun l => rfl⟩⟩
  · intro l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simpa using hzR
    · simpa using hRR (C.W_mem j)
  · intro f hf h1
    exact memIdealSpan_sum_elim_iff.1 (hmax f hf h1)

end Desingularization.SemistableReduction.Charts
