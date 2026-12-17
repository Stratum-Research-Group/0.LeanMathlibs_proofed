import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
import Desingularization.LogResolution.AdditivePolynomials.ResidueOfNormLeOne
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.CoefficientBounds
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.SubstSeriesSubring
import Desingularization.CompleteValuedFields.EvalTsum
import Desingularization.LogResolution.AdditivePolynomials.SeriesRescaling
import Desingularization.BoundedPowerSeries.MonomialEvaluation
import Desingularization.LogResolution.AdditivePolynomials.BoundedSubalgebraResidue
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluationMultiplicative
universe u

section

open scoped NNReal
open MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

def ExistsIsometricAutMoving : Prop :=
  ∀ (N : Type u) [NormedField N] [IsUltrametricDist N] [CompleteSpace N] (K K1 : Subfield N) (π x : N),
    K ≤ K1 → (∀ y ∈ K1, IsAlgebraic K y) → π ∈ K → π ≠ 0 → ‖x‖ = ‖π‖ →
    (¬ ∃ f : Polynomial N, f.Monic ∧ (∀ i, f.coeff i ∈ K ∧ ‖f.coeff i‖ ≤ 1) ∧ ‖f.eval (x / π)‖ < 1) →
    ∃ (Om : Type u) (_ : NormedField Om) (_ : IsUltrametricDist Om) (_ : CompleteSpace Om) (_ : IsAlgClosed Om)
      (ξ : N →+* Om) (h : Om ≃+* Om), (∀ y, ‖ξ y‖ = ‖y‖) ∧ (∀ y, ‖h y‖ = ‖y‖) ∧ (∀ y ∈ K1, h (ξ y) = ξ y) ∧
      ‖h (ξ x) - ξ x‖ = ‖x‖

theorem VisibilityData.embedding_mem_extendedField {p : ℕ} (D : VisibilityData.{u} p) {x : D.Kb} (hx : x ∈ D.E) : D.emb x ∈ D.EP := by
  have : D.emb x ∈ (D.EP : Set D.KbP) := by
    rw [D.EP_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ⟨x, hx, rfl⟩))
  exact this

theorem VisibilityData.taylorAnchor_mem_extendedField {p : ℕ} (D : VisibilityData.{u} p) (c : D.kst) : D.alP c ∈ D.EP := by
  have : D.alP c ∈ (D.EP : Set D.KbP) := by
    rw [D.EP_eq]
    exact subset_closure (Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
  exact this

theorem VisibilityData.norm_gaussVar {p : ℕ} (D : VisibilityData.{u} p) (b : Fin D.e'') : ‖D.Y b‖ = D.ρ' := by
  have hev : MvPolynomial.eval₂ D.emb D.Y (MvPolynomial.X b) = D.Y b := MvPolynomial.eval₂_X _ _ _
  apply le_antisymm
  · have := D.gauss_le (MvPolynomial.X b) D.ρ' (fun I => by
      rw [MvPolynomial.coeff_X]
      by_cases h : Finsupp.single b 1 = I
      · subst h; simp
      · simp [h, D.ρ'_pos.le])
    rwa [hev] at this
  · have := D.gauss_ge (MvPolynomial.X b) (Finsupp.single b 1)
    rw [hev, MvPolynomial.coeff_X] at this
    simpa using this

theorem VisibilityData.HasFiniteFixingExtension.isAlgebraic_extendedField {p : ℕ} {D : VisibilityData.{u} p} {K1P : Subfield D.KbP} {ρ'' : ℝ} (hH : D.HasFiniteFixingExtension K1P ρ'') :
    ∀ y ∈ K1P, IsAlgebraic D.EP y := by
  obtain ⟨_, ⟨S, hS, hK⟩, _, _⟩ := hH
  have hI : Algebra.IsAlgebraic D.EP (IntermediateField.adjoin D.EP (S : Set D.KbP)) :=
    IntermediateField.isAlgebraic_adjoin (fun x hx => (hS x hx).isIntegral)
  intro y hy
  have hr : Set.range (algebraMap D.EP D.KbP) = (D.EP : Set D.KbP) := by
    ext z; exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hy' : y ∈ (IntermediateField.adjoin D.EP (S : Set D.KbP)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, hr]; rw [hK] at hy; exact hy
  have hi : IsIntegral D.EP (⟨y, hy'⟩ : IntermediateField.adjoin D.EP (S : Set D.KbP)) :=
    (hI.isAlgebraic _).isIntegral
  exact hi.algebraMap (B := D.KbP) |>.isAlgebraic

theorem coordQuotientIsIntegralCharP_of_existsIsometricAutMoving (hM : ExistsIsometricAutMoving.{u}) : CoordQuotientIsIntegralCharP.{u} := by
  intro p _ D _ K1P ρ'' hH hπ b
  by_contra hne
  have hπE : D.emb D.π' ∈ D.EP := D.embedding_mem_extendedField (D.Pf_le hπ)
  have hπ0 : D.emb D.π' ≠ 0 := by
    intro h0; have := D.emb_iso D.π'; rw [h0, norm_zero, D.π'_norm] at this; linarith [D.ρ'_pos]
  have hnorm : ‖D.Y b‖ = ‖D.emb D.π'‖ := by rw [D.norm_gaussVar, D.emb_iso, D.π'_norm]
  obtain ⟨Om, _, _, _, _, ξ, h, hξ, hh, hfix, hmove⟩ :=
    hM D.KbP D.EP K1P (D.emb D.π') (D.Y b) hH.1 hH.isAlgebraic_extendedField hπE hπ0 hnorm hne
  have hb := hH.2.2.2 Om ξ h hξ hh hfix b
  have hA : h (ξ (D.alP (D.ss b))) = ξ (D.alP (D.ss b)) := hfix _ (hH.1 (D.taylorAnchor_mem_extendedField _))
  have he : D.emb (D.al (D.ss b)) = D.alP (D.ss b) - D.Y b := by rw [D.alP_ss]; ring
  rw [he, map_sub, map_sub, hA] at hb
  have : ξ (D.alP (D.ss b)) - h (ξ (D.Y b)) - (ξ (D.alP (D.ss b)) - ξ (D.Y b)) = -(h (ξ (D.Y b)) - ξ (D.Y b)) := by ring
  rw [this, norm_neg, hmove, D.norm_gaussVar] at hb
  linarith [hH.2.2.1]

namespace TaylorSpanResidues
variable {p : ℕ} (D : VisibilityData.{u} p)

def taylorSpan (E₀ : Subring D.Kb) : Subring D.KbP where
  carrier := {z | ∃ (n : ℕ) (a : Fin n → D.Kb) (c : Fin n → D.kst), (∀ i, a i ∈ E₀) ∧
    z = ∑ i, D.emb (a i) * D.alP (c i)}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, fun _ => E₀.one_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, a, c, ha, rfl⟩ ⟨m, a', c', ha', rfl⟩
    refine ⟨n + m, Fin.append a a', Fin.append c c', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using ha j
      · simpa using ha' j
    · rw [Fin.sum_univ_add]; simp
  mul_mem' := by
    rintro _ _ ⟨n, a, c, ha, rfl⟩ ⟨m, a', c', ha', rfl⟩
    refine ⟨n * m, fun k => a (finProdFinEquiv.symm k).1 * a' (finProdFinEquiv.symm k).2,
      fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2,
      fun k => E₀.mul_mem (ha _) (ha' _), ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    rw [← finProdFinEquiv.symm.sum_comp (fun q : Fin n × Fin m =>
      D.emb (a q.1) * D.alP (c q.1) * (D.emb (a' q.2) * D.alP (c' q.2)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul]; ring
  neg_mem' := by
    rintro _ ⟨n, a, c, ha, rfl⟩
    exact ⟨n, fun i => -a i, c, fun i => E₀.neg_mem (ha i), by simp [Finset.sum_neg_distrib]⟩

theorem taylorAnchor_mem_taylorSpan (E₀ : Subring D.Kb) (c : D.kst) : D.alP c ∈ taylorSpan D E₀ :=
  ⟨1, fun _ => 1, fun _ => c, fun _ => E₀.one_mem, by simp⟩

theorem embedding_mem_taylorSpan (E₀ : Subring D.Kb) {e : D.Kb} (he : e ∈ E₀) : D.emb e ∈ taylorSpan D E₀ :=
  ⟨1, fun _ => e, fun _ => 1, fun _ => he, by simp⟩

theorem extendedField_subset_closure_taylorSpan (E₀ : Subring D.Kb)
    (hdense : ∀ x ∈ D.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε) :
    ∀ x ∈ D.EP, x ∈ closure ((Subfield.closure (taylorSpan D E₀ : Set D.KbP) : Subfield D.KbP) : Set D.KbP) := by
  set Q := Subfield.closure (taylorSpan D E₀ : Set D.KbP)
  let C : Subfield D.KbP :=
    { carrier := closure (Q : Set D.KbP)
      zero_mem' := subset_closure Q.zero_mem
      one_mem' := subset_closure Q.one_mem
      add_mem' := fun hx hy => map_mem_closure₂ continuous_add hx hy (fun a ha b hb => Q.add_mem ha hb)
      mul_mem' := fun hx hy => map_mem_closure₂ continuous_mul hx hy (fun a ha b hb => Q.mul_mem ha hb)
      neg_mem' := fun hx => map_mem_closure continuous_neg hx (fun a ha => Q.neg_mem ha)
      inv_mem' := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]; exact subset_closure Q.zero_mem
        · have := (continuousAt_inv₀ hx0).continuousWithinAt.mem_closure_image hx
          have hinv : (fun a : D.KbP => a⁻¹) '' (Q : Set D.KbP) ⊆ Q := by
            rintro _ ⟨a, ha, rfl⟩
            exact Q.inv_mem ha
          exact closure_mono hinv this }
  have hle : Subfield.closure ((D.emb '' (D.E : Set D.Kb)) ∪ Set.range D.alP) ≤ C := by
    rw [Subfield.closure_le]
    rintro _ (⟨e, he, rfl⟩ | ⟨c, rfl⟩)
    · refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨a, ha, b, hb, hb0, hlt⟩ := hdense e he ε hε
      refine ⟨D.emb a / D.emb b, Q.div_mem (Subfield.subset_closure (embedding_mem_taylorSpan D E₀ ha))
        (Subfield.subset_closure (embedding_mem_taylorSpan D E₀ hb)), ?_⟩
      rw [dist_eq_norm, ← map_div₀, ← map_sub, D.emb_iso]; exact hlt
    · exact subset_closure (Subfield.subset_closure (taylorAnchor_mem_taylorSpan D E₀ c))
  intro x hx
  have hx' : x ∈ closure (Subfield.closure ((D.emb '' (D.E : Set D.Kb)) ∪ Set.range D.alP) : Set D.KbP) := by
    rw [← D.EP_eq]; exact hx
  exact closure_minimal hle isClosed_closure hx'

def baseResidueField : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP) where
  carrier := {r | ∃ x : D.Kb, ‖x‖ ≤ 1 ∧ residueOfNormLeOne (D.emb x) = r}
  zero_mem' := ⟨0, by simp, by rw [map_zero, residueOfNormLeOne_zero]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residueOfNormLeOne_one]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, norm_add_le_one hx hy, by rw [map_add, residueOfNormLeOne_add (by rwa [D.emb_iso]) (by rwa [D.emb_iso])]⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, norm_mul_le_one hx hy, by rw [map_mul, residueOfNormLeOne_mul (by rwa [D.emb_iso]) (by rwa [D.emb_iso])]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, by rwa [norm_neg], by rw [map_neg, residueOfNormLeOne_neg (by rwa [D.emb_iso])]⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h1 : ‖x‖ < 1
    · have : residueOfNormLeOne (D.emb x) = 0 := (residueOfNormLeOne_eq_zero_iff (by rwa [D.emb_iso])).2 (by rwa [D.emb_iso])
      exact ⟨0, by simp, by rw [this, inv_zero, map_zero, residueOfNormLeOne_zero]⟩
    · have h1' : ‖x‖ = 1 := le_antisymm hx (not_lt.1 h1)
      refine ⟨x⁻¹, by rw [norm_inv, h1', inv_one], ?_⟩
      rw [map_inv₀, residueOfNormLeOne_inv (by rw [D.emb_iso, h1'])]

def unitResidues (E₀ : Subring D.Kb) : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP) := {r | ∃ z ∈ taylorSpan D E₀, ‖z‖ = 1 ∧ residueOfNormLeOne z = r}

theorem residueOfNormLeOne_mem_adjoin_unitResidues (E₀ : Subring D.Kb) (hPf : ∀ x ∈ D.Pf, x ∈ E₀)
    (hdense : ∀ x ∈ D.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε)
    {x : D.KbP} (hx : x ∈ D.EP) (hx1 : ‖x‖ ≤ 1) : residueOfNormLeOne x ∈ IntermediateField.adjoin (baseResidueField D) (unitResidues D E₀) := by
  by_cases h1 : ‖x‖ < 1
  · rw [(residueOfNormLeOne_eq_zero_iff hx1).2 h1]; exact zero_mem _
  have hx1' : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 h1)
  obtain ⟨q, hq, hxq⟩ := Metric.mem_closure_iff.1 (extendedField_subset_closure_taylorSpan D E₀ hdense x hx) 1 one_pos
  rw [dist_eq_norm] at hxq
  obtain ⟨u, hu, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hq
  rw [Subring.closure_eq] at hu hw
  have hq1 : ‖u / w‖ = 1 := by
    apply le_antisymm
    · have : u / w = x - (x - u / w) := by ring
      rw [this]; exact norm_sub_le_one hx1 hxq.le
    · by_contra hlt; rw [not_le] at hlt
      have : x = u / w + (x - u / w) := by ring
      have := (IsUltrametricDist.norm_add_le_max (u / w) (x - u / w)).trans_lt (max_lt hlt hxq)
      rw [← ‹x = u / w + (x - u / w)›] at this; linarith
  have hw0 : w ≠ 0 := by rintro rfl; rw [div_zero, norm_zero] at hq1; exact zero_ne_one hq1
  obtain ⟨σ, hσ, hσn⟩ := D.Pf_onto ‖w‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hσ0 : D.emb σ ≠ 0 := by
    intro h; have := D.emb_iso σ; rw [h, norm_zero, hσn] at this
    exact (inv_pos.2 hwn).ne' this.symm
  have hw' : ‖D.emb σ * w‖ = 1 := by rw [norm_mul, D.emb_iso, hσn, inv_mul_cancel₀ hwn.ne']
  have hquot : u / w = (D.emb σ * u) / (D.emb σ * w) := by field_simp
  have hu' : ‖D.emb σ * u‖ = 1 := by
    have : D.emb σ * u = (u / w) * (D.emb σ * w) := by field_simp
    rw [this, norm_mul, hq1, hw', one_mul]
  have hG1 : residueOfNormLeOne (D.emb σ * u) ∈ unitResidues D E₀ :=
    ⟨_, (taylorSpan D E₀).mul_mem (embedding_mem_taylorSpan D E₀ (hPf σ hσ)) hu, hu', rfl⟩
  have hG2 : residueOfNormLeOne (D.emb σ * w) ∈ unitResidues D E₀ :=
    ⟨_, (taylorSpan D E₀).mul_mem (embedding_mem_taylorSpan D E₀ (hPf σ hσ)) hw, hw', rfl⟩
  have hrs : residueOfNormLeOne x = residueOfNormLeOne (D.emb σ * u) * (residueOfNormLeOne (D.emb σ * w))⁻¹ := by
    rw [residueOfNormLeOne_eq_of_norm_sub_lt_one hx1 hq1.le hxq, hquot, div_eq_mul_inv, residueOfNormLeOne_mul hu'.le (by rw [norm_inv, hw', inv_one]),
      residueOfNormLeOne_inv hw']
  rw [hrs]
  exact mul_mem (IntermediateField.subset_adjoin _ _ hG1) (inv_mem (IntermediateField.subset_adjoin _ _ hG2))

theorem isAlgebraic_residueOfNormLeOne_of_monic (E₀ : Subring D.Kb) (hPf : ∀ x ∈ D.Pf, x ∈ E₀)
    (hdense : ∀ x ∈ D.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε)
    {w : D.KbP} (hw : ‖w‖ ≤ 1) (f : Polynomial D.KbP) (hf : f.Monic)
    (hc : ∀ i, f.coeff i ∈ D.EP ∧ ‖f.coeff i‖ ≤ 1) (hlt : ‖f.eval w‖ < 1) :
    IsAlgebraic (IntermediateField.adjoin (baseResidueField D) (unitResidues D E₀)) (residueOfNormLeOne w) := by
  set L := IntermediateField.adjoin (baseResidueField D) (unitResidues D E₀)
  let cf : ℕ → L := fun i => ⟨residueOfNormLeOne (f.coeff i), residueOfNormLeOne_mem_adjoin_unitResidues D E₀ hPf hdense (hc i).1 (hc i).2⟩
  let q : Polynomial L := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (cf i) * Polynomial.X ^ i
  have hev : residueOfNormLeOne (f.eval w) = ∑ i ∈ Finset.range (f.natDegree + 1), residueOfNormLeOne (f.coeff i) * residueOfNormLeOne w ^ i := by
    rw [Polynomial.eval_eq_sum_range, residueOfNormLeOne_sum _ _ (fun i _ => norm_mul_le_one (hc i).2 (norm_pow_le_one hw i))]
    exact Finset.sum_congr rfl fun i _ => by rw [residueOfNormLeOne_mul (hc i).2 (norm_pow_le_one hw i), residueOfNormLeOne_pow hw]
  refine ⟨q, ?_, ?_⟩
  · intro hq
    have h1 := congrArg (fun r : Polynomial L => ((r.coeff f.natDegree : L) : Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP)) hq
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
    rw [Finset.sum_ite_eq] at h1
    simp only [Finset.mem_range, Nat.lt_succ_self, if_true, cf, hf.coeff_natDegree, residueOfNormLeOne_one] at h1
    exact one_ne_zero h1
  · simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have h0 : residueOfNormLeOne (f.eval w) = 0 := (residueOfNormLeOne_eq_zero_iff hlt.le).2 hlt
    rw [hev] at h0
    exact h0

theorem prod_div_pow_eq_div_pow_degree {e : ℕ} (Y : Fin e → D.KbP) (π : D.KbP) (d : Fin e →₀ ℕ) :
    d.prod (fun i n => (Y i / π) ^ n) = d.prod (fun i n => Y i ^ n) / π ^ d.degree := by
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rfl

theorem norm_coeff_le_norm_sum_gaussVar_monomials (π'' : D.Kb) (hπ : ‖π''‖ = D.ρ') (S : Finset (Fin D.e'' →₀ ℕ)) (x : (Fin D.e'' →₀ ℕ) → D.Kb)
    {d0 : Fin D.e'' →₀ ℕ} (hd0 : d0 ∈ S) :
    ‖x d0‖ ≤ ‖∑ d ∈ S, D.emb (x d) * d.prod (fun i n => (D.Y i / D.emb π'') ^ n)‖ := by
  have hπ0 : π'' ≠ 0 := by intro h; rw [h, norm_zero] at hπ; linarith [D.ρ'_pos]
  let F : MvPolynomial (Fin D.e'') D.Kb :=
    ∑ d ∈ S, MvPolynomial.monomial d (x d * (π'' ^ d.degree)⁻¹)
  have hcoeff : F.coeff d0 = x d0 * (π'' ^ d0.degree)⁻¹ := by
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' S d0, if_pos hd0]
  have hev : MvPolynomial.eval₂ D.emb D.Y F =
      ∑ d ∈ S, D.emb (x d) * d.prod (fun i n => (D.Y i / D.emb π'') ^ n) := by
    simp only [F, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [prod_div_pow_eq_div_pow_degree, map_mul, map_inv₀, map_pow]; ring
  have := D.gauss_ge F d0
  rw [hcoeff, hev, norm_mul, norm_inv, norm_pow, hπ] at this
  have hρ : 0 < D.ρ' ^ d0.degree := pow_pos D.ρ'_pos _
  rwa [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one] at this

theorem residueOfNormLeOne_sum_monomials {e : ℕ} (S : Finset (Fin e →₀ ℕ)) (x : (Fin e →₀ ℕ) → D.KbP) (w : Fin e → D.KbP)
    (hx : ∀ d ∈ S, ‖x d‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    residueOfNormLeOne (∑ d ∈ S, x d * d.prod (fun i n => w i ^ n)) =
      ∑ d ∈ S, residueOfNormLeOne (x d) * d.prod (fun i n => residueOfNormLeOne (w i) ^ n) := by
  have hp : ∀ d : Fin e →₀ ℕ, ‖d.prod (fun i n => w i ^ n)‖ ≤ 1 := fun d =>
    norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _
  rw [residueOfNormLeOne_sum _ _ fun d hd => norm_mul_le_one (hx d hd) (hp d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [residueOfNormLeOne_mul (hx d hd) (hp d), Finsupp.prod, Finsupp.prod, residueOfNormLeOne_prod _ _ fun i _ => norm_pow_le_one (hw i) _]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => residueOfNormLeOne_pow (hw i) _)

theorem norm_sum_monomials_le_one {e : ℕ} (S : Finset (Fin e →₀ ℕ)) (x : (Fin e →₀ ℕ) → D.KbP) (w : Fin e → D.KbP)
    (hx : ∀ d ∈ S, ‖x d‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖∑ d ∈ S, x d * d.prod (fun i n => w i ^ n)‖ ≤ 1 :=
  norm_sum_le_one _ _ fun d hd => norm_mul_le_one (hx d hd)
    (norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _)

theorem algebraicIndependent_residue_gaussVar_div (π'' : D.Kb) (hπ : ‖π''‖ = D.ρ') :
    AlgebraicIndependent (baseResidueField D) (fun b => residueOfNormLeOne (D.Y b / D.emb π'')) := by
  have hπ0 : D.emb π'' ≠ 0 := by
    intro h; have := D.emb_iso π''; rw [h, norm_zero, hπ] at this; linarith [D.ρ'_pos]
  have hw : ∀ b, ‖D.Y b / D.emb π''‖ = 1 := fun b => by
    rw [norm_div, D.norm_gaussVar, D.emb_iso, hπ, div_self D.ρ'_pos.ne']
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.1 hP0
  have hlift : ∀ d, ∃ x : D.Kb, ‖x‖ ≤ 1 ∧ residueOfNormLeOne (D.emb x) = ((P.coeff d : baseResidueField D) : Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP) := fun d => (P.coeff d).2
  choose x hx1 hx2 using hlift
  have hsum : MvPolynomial.aeval (fun b => residueOfNormLeOne (D.Y b / D.emb π'')) P =
      residueOfNormLeOne (∑ d ∈ P.support, D.emb (x d) * d.prod (fun i n => (D.Y i / D.emb π'') ^ n)) := by
    rw [residueOfNormLeOne_sum_monomials D _ _ _ (fun d _ => by rw [D.emb_iso]; exact hx1 d) (fun i => (hw i).le)]
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial, hx2]
    rfl
  rw [hsum] at hP
  have hle := norm_sum_monomials_le_one D P.support _ _ (fun d _ => by rw [D.emb_iso]; exact hx1 d) (fun i => (hw i).le)
  have hx0 : ‖x d0‖ = 1 := by
    refine le_antisymm (hx1 d0) (not_lt.1 fun hlt => hd0 ?_)
    have : residueOfNormLeOne (D.emb (x d0)) = 0 := (residueOfNormLeOne_eq_zero_iff (by rw [D.emb_iso]; exact hx1 d0)).2 (by rw [D.emb_iso]; exact hlt)
    exact Subtype.ext (by rw [← hx2 d0, this]; rfl)
  have hge := norm_coeff_le_norm_sum_gaussVar_monomials D π'' hπ P.support x (MvPolynomial.mem_support_iff.2 hd0)
  rw [hx0] at hge
  rw [residueOfNormLeOne_eq_zero_iff hle] at hP
  linarith

theorem exists_algebraicIndependent_mem_of_isAlgebraic {K : Type u} [Field K] (k : Subfield K) {n : ℕ} (y : Fin n → K)
    (hy : AlgebraicIndependent k y) (G : Set K) (halg : ∀ i, IsAlgebraic (Algebra.adjoin k G) (y i)) :
    ∃ φ : Fin n → K, AlgebraicIndependent k φ ∧ ∀ i, φ i ∈ G := by
  let M := AlgebraicIndependent.matroid k K
  have hYind : M.Indep (Set.range y) := hy.to_subtype_range
  have hsub : Set.range y ⊆ M.closure G := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).2 (halg i)
  have h1 : (Set.range y).encard ≤ M.eRk G := by
    have := hYind.encard_le_eRk_of_subset hsub; rwa [Matroid.eRk_closure_eq] at this
  obtain ⟨B, hB⟩ := M.exists_isBasis G (by simp [M])
  have hnB : ((n : ℕ) : ℕ∞) ≤ B.encard := by
    rw [hB.encard_eq_eRk]
    calc ((n : ℕ) : ℕ∞) = ENat.card (Fin n) := by simp
      _ ≤ (Set.range y).encard := hy.injective.encard_range.ge
      _ ≤ _ := h1
  obtain ⟨B', hB'B, hB'c⟩ := Set.exists_subset_encard_eq hnB
  have hfin : B'.Finite := Set.finite_of_encard_eq_coe hB'c
  have : Finite B' := hfin.to_subtype
  have hcard : Nat.card B' = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hB'c]; rfl
  let e := Finite.equivFinOfCardEq hcard
  have hind : AlgebraicIndependent k (fun x : B' => (x : K)) := (hB.indep.subset hB'B)
  refine ⟨fun i => (e.symm i : K), hind.comp _ e.symm.injective, fun i => hB.subset (hB'B (e.symm i).2)⟩

end TaylorSpanResidues

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorSpanResidues in
theorem existsAlgIndepReductionsCharP_of_coordQuotientIsIntegralCharP (hII : CoordQuotientIsIntegralCharP.{u}) : ExistsAlgIndepReductionsCharP.{u} := by
  intro p _ D hchar K1P ρ'' hH E₀ hPf hE0E hdense
  obtain ⟨π'', hπPf, hπn⟩ := D.Pf_onto D.ρ' D.ρ'_pos.le
  let D' : VisibilityData.{u} p := { D with π' := π'', π'_norm := hπn }
  have hExistsMonicSmallEval : ∀ b, ∃ f : Polynomial D.KbP, f.Monic ∧ (∀ i, f.coeff i ∈ D.EP ∧ ‖f.coeff i‖ ≤ 1) ∧
      ‖f.eval (D.Y b / D.emb π'')‖ < 1 := hII p D' hchar K1P ρ'' hH hπPf
  have hw1 : ∀ b, ‖D.Y b / D.emb π''‖ ≤ 1 := fun b => by
    rw [norm_div, D.norm_gaussVar, D.emb_iso, hπn, div_self D.ρ'_pos.ne']
  have halg : ∀ b, IsAlgebraic (Algebra.adjoin (baseResidueField D) (unitResidues D E₀)) (residueOfNormLeOne (D.Y b / D.emb π'')) := fun b => by
    obtain ⟨f, hf, hc, hlt⟩ := hExistsMonicSmallEval b
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_residueOfNormLeOne_of_monic D E₀ hPf hdense (hw1 b) f hf hc hlt)
  obtain ⟨φ, hφ, hφG⟩ := exists_algebraicIndependent_mem_of_isAlgebraic (baseResidueField D) _ (algebraicIndependent_residue_gaussVar_div D π'' hπn) _ halg
  choose z hzT hz1 hzr using hφG
  choose n a c ha hz using hzT
  let eq := finSigmaFinEquiv (m := D.e'') (n := n)
  let A : Fin D.e'' → Fin (∑ i, n i) → D.Kb := fun i l =>
    if (eq.symm l).1 = i then a (eq.symm l).1 (eq.symm l).2 else 0
  let C : Fin (∑ i, n i) → D.kst := fun l => c (eq.symm l).1 (eq.symm l).2
  have hsum : ∀ i, ∑ l, D.emb (A i l) * D.alP (C l) = z i := by
    intro i
    rw [hz i]
    have e1 : ∑ l, D.emb (A i l) * D.alP (C l) = ∑ s : (Σ j, Fin (n j)),
        D.emb (if s.1 = i then a s.1 s.2 else 0) * D.alP (c s.1 s.2) :=
      Equiv.sum_comp eq.symm (fun s : (Σ j, Fin (n j)) => D.emb (if s.1 = i then a s.1 s.2 else 0) * D.alP (c s.1 s.2))
    rw [e1, Fintype.sum_sigma]
    simp only [apply_ite D.emb, map_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
    · intro j _ hj; simp [hj]
    · simp
  refine ⟨∑ i, n i, A, C, fun i l => ?_, fun i => by rw [hsum i, hz1 i], fun F hF1 hF => ?_⟩
  · simp only [A]; split_ifs
    · exact ha _ _
    · exact E₀.zero_mem
  · have hfun : (fun i => ∑ l, D.emb (A i l) * D.alP (C l)) = z := funext hsum
    rw [hfun, MvPolynomial.eval₂_eq]
    have hx : ∀ d ∈ F.support, ‖D.emb (F.coeff d)‖ ≤ 1 := fun d _ => by rw [D.emb_iso]; exact hF1 d
    have hle := norm_sum_monomials_le_one D F.support _ z hx (fun i => (hz1 i).le)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have h0 := (residueOfNormLeOne_eq_zero_iff hle).2 hlt
    rw [residueOfNormLeOne_sum_monomials D F.support _ z hx (fun i => (hz1 i).le)] at h0
    let P : MvPolynomial (Fin D.e'') (baseResidueField D) := ∑ d ∈ F.support,
      MvPolynomial.monomial d ⟨residueOfNormLeOne (D.emb (F.coeff d)), F.coeff d, hF1 d, rfl⟩
    have hP : MvPolynomial.aeval φ P = 0 := by
      rw [← h0]
      simp only [P, map_sum, MvPolynomial.aeval_monomial, hzr]
      rfl
    obtain ⟨I0, hI0⟩ := hF
    have hI0s : I0 ∈ F.support := MvPolynomial.mem_support_iff.2 (fun h => by rw [h, norm_zero] at hI0; exact zero_ne_one hI0)
    have hP0 : P ≠ 0 := by
      intro hP0
      have h1 := congrArg (fun Q : MvPolynomial (Fin D.e'') (baseResidueField D) => ((Q.coeff I0 : baseResidueField D) : Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP)) hP0
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply] at h1
      rw [Finset.sum_ite_eq' F.support I0, if_pos hI0s] at h1
      have : ‖D.emb (F.coeff I0)‖ < 1 := (residueOfNormLeOne_eq_zero_iff (hx I0 hI0s)).1 h1
      rw [D.emb_iso, hI0] at this; exact lt_irrefl _ this
    exact hP0 ((algebraicIndependent_iff.1 hφ) P hP)

theorem existsAlgIndepReductionsCharP_of_existsIsometricAutMoving (hM : ExistsIsometricAutMoving.{u}) : ExistsAlgIndepReductionsCharP.{u} := existsAlgIndepReductionsCharP_of_coordQuotientIsIntegralCharP (coordQuotientIsIntegralCharP_of_existsIsometricAutMoving hM)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift

section
theorem algebraicIndependent_map_of_algebraicIndependent {k K : Type u} [Field k] [Field K] [Algebra k K] {e : ℕ}
    (P : Fin e → MvPolynomial (Fin e) k) (h : AlgebraicIndependent k P) :
    AlgebraicIndependent K (fun i => MvPolynomial.map (algebraMap k K) (P i)) := by
  classical
  have htr : IsTranscendenceBasis k P := by
    apply h.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  have halg := htr.isAlgebraic
  set φ : MvPolynomial (Fin e) k →ₐ[k] MvPolynomial (Fin e) K := MvPolynomial.mapAlgHom (Algebra.ofId k K)
  have hφinj : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap k K).injective
  set P' : Fin e → MvPolynomial (Fin e) K := fun i => MvPolynomial.map (algebraMap k K) (P i)
  have hφP : ∀ i, P' i = φ (P i) := fun i => rfl
  set A := Algebra.adjoin k (Set.range P)
  set A' := Algebra.adjoin K (Set.range P')
  have hmap : ∀ x ∈ A, φ x ∈ A' := by
    intro x hx
    have : φ x ∈ (A.map φ) := Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at this
    have hle : Algebra.adjoin k (Set.range (φ ∘ P)) ≤ A'.restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      show φ (P i) ∈ A'
      rw [← hφP i]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle this
  let ψ₀ : A →+* MvPolynomial (Fin e) K := (φ : MvPolynomial (Fin e) k →+* MvPolynomial (Fin e) K).comp
    (A.val : A →+* MvPolynomial (Fin e) k)
  let ψ : A →+* A' := ψ₀.codRestrict A' (fun x => hmap x x.2)
  have hψinj : Function.Injective ψ := fun x y hxy => Subtype.ext (hφinj (congrArg Subtype.val hxy))
  have hψc : ∀ x : A, ((ψ x : A') : MvPolynomial (Fin e) K) = φ x := fun _ => rfl
  have hX : ∀ b : Fin e, IsAlgebraic A' (MvPolynomial.X b : MvPolynomial (Fin e) K) := by
    intro b
    obtain ⟨q, hq0, hq⟩ := halg.isAlgebraic (MvPolynomial.X b : MvPolynomial (Fin e) k)
    refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff hψinj).mpr hq0, ?_⟩
    rw [Polynomial.aeval_def] at hq
    have h1 : (φ : MvPolynomial (Fin e) k →+* MvPolynomial (Fin e) K)
        (Polynomial.eval₂ (algebraMap A (MvPolynomial (Fin e) k)) (MvPolynomial.X b) q) = 0 := by
      rw [hq, map_zero]
    rw [Polynomial.hom_eval₂] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap A' (MvPolynomial (Fin e) K)).comp ψ =
        (φ : MvPolynomial (Fin e) k →+* MvPolynomial (Fin e) K).comp (algebraMap A (MvPolynomial (Fin e) k)) :=
      RingHom.ext fun x => hψc x
    have e2 : (φ : MvPolynomial (Fin e) k →+* MvPolynomial (Fin e) K) (MvPolynomial.X b) = MvPolynomial.X b := by
      simp [φ]
    rw [e1]; rw [e2] at h1; exact h1
  have hall : Algebra.IsAlgebraic A' (MvPolynomial (Fin e) K) := by
    haveI : IsDomain A' := inferInstance
    let S := Subalgebra.algebraicClosure A' (MvPolynomial (Fin e) K)
    have hS : ∀ x, x ∈ S := by
      intro x
      induction x using MvPolynomial.induction_on with
      | C a =>
        have : (MvPolynomial.C a : MvPolynomial (Fin e) K) = algebraMap A' _ ⟨MvPolynomial.C a,
          Subalgebra.algebraMap_mem A' a⟩ := rfl
        rw [this]; exact S.algebraMap_mem _
      | add f g hf hg => exact S.add_mem hf hg
      | mul_X f b hf => exact S.mul_mem hf ((Subalgebra.mem_algebraicClosure _ _).mpr (hX b))
    exact ⟨fun x => (Subalgebra.mem_algebraicClosure _ _).mp (hS x)⟩
  have htr' : IsTranscendenceBasis K P' := by
    apply Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  exact htr'.1

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift
end

section
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift

variable {Kb Om : Type u} [NormedField Kb] [IsUltrametricDist Kb] [NormedField Om] [IsUltrametricDist Om]

theorem norm_eq_one_of_norm_sub_lt_one {x w : Om} (hx : ‖x‖ = 1) (hw : ‖w‖ ≤ 1) (h : ‖x - w‖ < 1) : ‖w‖ = 1 := by
  refine le_antisymm hw (not_lt.1 fun hlt => ?_)
  have : x = (x - w) + w := by ring
  have h2 := (IsUltrametricDist.norm_add_le_max (x - w) w).trans_lt (max_lt h hlt)
  rw [← this, hx] at h2; exact lt_irrefl _ h2

def liftableResidues (ξ : Kb →+* Om) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (F₁ : Subfield Om) (hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1) :
    Subfield F₁ where
  carrier := {x | ∃ z : Kb, ‖z‖ ≤ 1 ∧ ‖(x : Om) - ξ z‖ < 1}
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨z, hz, hxz⟩ ⟨z', hz', hyz⟩
    refine ⟨z + z', norm_add_le_one hz hz', ?_⟩
    have : ((x + y : F₁) : Om) - ξ (z + z') = ((x : Om) - ξ z) + ((y : Om) - ξ z') := by
      push_cast; rw [map_add]; ring
    rw [this]; exact norm_add_lt_one hxz hyz
  mul_mem' := by
    rintro x y ⟨z, hz, hxz⟩ ⟨z', hz', hyz⟩
    refine ⟨z * z', norm_mul_le_one hz hz', ?_⟩
    have hx1 : ‖(x : Om)‖ ≤ 1 := by
      by_cases h0 : (x : Om) = 0
      · rw [h0, norm_zero]; exact zero_le_one
      · exact (hF _ x.2 h0).le
    have : ((x * y : F₁) : Om) - ξ (z * z') = (x : Om) * ((y : Om) - ξ z') + ((x : Om) - ξ z) * ξ z' := by
      push_cast; rw [map_mul]; ring
    rw [this]
    exact norm_add_lt_one (norm_mul_lt_one_of_le_of_lt hx1 hyz) (norm_mul_lt_one_of_lt_of_le hxz (by rw [hξ]; exact hz'))
  neg_mem' := by
    rintro x ⟨z, hz, hxz⟩
    refine ⟨-z, by rwa [norm_neg], ?_⟩
    have : ((-x : F₁) : Om) - ξ (-z) = -((x : Om) - ξ z) := by push_cast; rw [map_neg]; ring
    rw [this, norm_neg]; exact hxz
  inv_mem' := by
    rintro x ⟨z, hz, hxz⟩
    by_cases h0 : (x : Om) = 0
    · refine ⟨0, by simp, ?_⟩
      have : ((x⁻¹ : F₁) : Om) = 0 := by push_cast; rw [h0, inv_zero]
      rw [this, map_zero, sub_zero, norm_zero]; exact zero_lt_one
    · have hx1 : ‖(x : Om)‖ = 1 := hF _ x.2 h0
      have hz1 : ‖ξ z‖ = 1 := norm_eq_one_of_norm_sub_lt_one hx1 (by rw [hξ]; exact hz) hxz
      have hz0 : ξ z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      refine ⟨z⁻¹, by rw [norm_inv, ← hξ, hz1, inv_one], ?_⟩
      have : ((x⁻¹ : F₁) : Om) - ξ z⁻¹ = (ξ z - (x : Om)) / ((x : Om) * ξ z) := by
        push_cast; rw [map_inv₀]; field_simp
      rw [this, norm_div, norm_mul, hx1, hz1, one_mul, div_one, norm_sub_rev]; exact hxz

lemma mem_liftableResidues_iff {ξ : Kb →+* Om} {hξ : ∀ x, ‖ξ x‖ = ‖x‖} {F₁ : Subfield Om} {hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1}
    {x : F₁} : x ∈ liftableResidues ξ hξ F₁ hF ↔ ∃ z : Kb, ‖z‖ ≤ 1 ∧ ‖(x : Om) - ξ z‖ < 1 := Iff.rfl

theorem residueOfNormLeOne_sum_mul_prod_pow {F : Type u} [NormedField F] [IsUltrametricDist F] {e : ℕ} (S : Finset (Fin e →₀ ℕ))
    (x : (Fin e →₀ ℕ) → F) (w : Fin e → F) (hx : ∀ d ∈ S, ‖x d‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1) :
    residueOfNormLeOne (∑ d ∈ S, x d * d.prod (fun i n => w i ^ n)) =
      ∑ d ∈ S, residueOfNormLeOne (x d) * d.prod (fun i n => residueOfNormLeOne (w i) ^ n) := by
  have hp : ∀ d : Fin e →₀ ℕ, ‖d.prod (fun i n => w i ^ n)‖ ≤ 1 := fun d =>
    norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _
  rw [residueOfNormLeOne_sum _ _ fun d hd => norm_mul_le_one (hx d hd) (hp d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [residueOfNormLeOne_mul (hx d hd) (hp d), Finsupp.prod, Finsupp.prod, residueOfNormLeOne_prod _ _ fun i _ => norm_pow_le_one (hw i) _]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => residueOfNormLeOne_pow (hw i) _)

theorem algebraicIndependent_of_norm_eval_eq_one (ξ : Kb →+* Om) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (F₁ : Subfield Om) (hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1)
    {e : ℕ} (y : Fin e → Om) (ybar : Fin e → F₁) (hy : ∀ b, ‖y b‖ ≤ 1) (hyb : ∀ b, ‖y b - ybar b‖ < 1)
    (hind : ∀ F : MvPolynomial (Fin e) Kb, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
      ‖MvPolynomial.eval₂ ξ y F‖ = 1) :
    AlgebraicIndependent (liftableResidues ξ hξ F₁ hF) ybar := by
  have hF1 : ∀ x : F₁, ‖(x : Om)‖ ≤ 1 := fun x => by
    by_cases h0 : (x : Om) = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · exact (hF _ x.2 h0).le
  rw [algebraicIndependent_iff]
  intro G hG
  by_contra hG0
  obtain ⟨d0, hd0⟩ := MvPolynomial.ne_zero_iff.1 hG0
  choose z hz1 hz2 using fun d => mem_liftableResidues_iff.1 (G.coeff d).2
  let F : MvPolynomial (Fin e) Kb := ∑ d ∈ G.support, MvPolynomial.monomial d (z d)
  have hcoeff : ∀ I, F.coeff I = if I ∈ G.support then z I else 0 := fun I => by
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have hd0s : d0 ∈ G.support := MvPolynomial.mem_support_iff.2 hd0
  have hzd0 : ‖z d0‖ = 1 := by
    have hne : ((G.coeff d0).1 : Om) ≠ 0 := by
      intro h; apply hd0; exact Subtype.ext (Subtype.ext h)
    rw [← hξ]; exact norm_eq_one_of_norm_sub_lt_one (hF _ (G.coeff d0).1.2 hne) (by rw [hξ]; exact hz1 d0) (hz2 d0)
  have h1 := hind F (fun I => by rw [hcoeff]; split_ifs; exacts [hz1 I, by simp])
    ⟨d0, by rw [hcoeff, if_pos hd0s, hzd0]⟩
  have hev : MvPolynomial.eval₂ ξ y F = ∑ d ∈ G.support, ξ (z d) * d.prod (fun i n => y i ^ n) := by
    simp only [F, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
  have hag : (((MvPolynomial.aeval ybar G : F₁)) : Om) =
      ∑ d ∈ G.support, ((G.coeff d).1 : Om) * d.prod (fun i n => (ybar i : Om) ^ n) := by
    conv_lhs => rw [G.as_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod]
    push_cast
    rfl
  rw [hG] at hag
  have hr1 : residueOfNormLeOne (MvPolynomial.eval₂ ξ y F) =
      ∑ d ∈ G.support, residueOfNormLeOne (ξ (z d)) * d.prod (fun i n => residueOfNormLeOne (y i) ^ n) := by
    rw [hev]; exact residueOfNormLeOne_sum_mul_prod_pow _ _ _ (fun d _ => by rw [hξ]; exact hz1 d) hy
  have hr2 : residueOfNormLeOne ((0 : F₁) : Om) =
      ∑ d ∈ G.support, residueOfNormLeOne ((G.coeff d).1 : Om) * d.prod (fun i n => residueOfNormLeOne ((ybar i : Om)) ^ n) := by
    rw [hag]; exact residueOfNormLeOne_sum_mul_prod_pow _ _ _ (fun d _ => hF1 _) (fun i => hF1 _)
  have heq : residueOfNormLeOne (MvPolynomial.eval₂ ξ y F) = 0 := by
    rw [hr1, show (0 : Desingularization.NonarchimedeanAnalysis.NormResidueField Om) = residueOfNormLeOne ((0 : F₁) : Om) by simp [residueOfNormLeOne_zero], hr2]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hξ]; exact hz1 d) (hF1 _) (by rw [norm_sub_rev]; exact hz2 d)]
    congr 1
    exact congrArg _ (funext fun i => funext fun n => by rw [residueOfNormLeOne_eq_of_norm_sub_lt_one (hy i) (hF1 _) (hyb i)])
  have hle : ‖MvPolynomial.eval₂ ξ y F‖ ≤ 1 := h1.le
  rw [residueOfNormLeOne_eq_zero_iff hle, h1] at heq
  exact lt_irrefl _ heq

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift
end

section
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift

theorem finite_setOf_le_norm_of_le_geometric {Om : Type u} [NormedField Om] {e : ℕ} (t : (Fin e →₀ ℕ) → Om) {B ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ μ, ‖t μ‖ ≤ B * ρ ^ μ.degree) (ε : ℝ) (hε : 0 < ε) :
    {μ | ε ≤ ‖t μ‖}.Finite := by
  set C' := max B 0 + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC') hρ
  apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin e) N).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hlt
  rw [not_le] at hlt
  have : ‖t I‖ < ε := by
    calc ‖t I‖ ≤ B * ρ ^ I.degree := h I
      _ ≤ C' * ρ ^ N := by
        apply mul_le_mul (by simp [C']; linarith [le_max_left B 0])
          (pow_le_pow_of_le_one hρ0 hρ.le hlt.le) (pow_nonneg hρ0 _) hC'.le
      _ < ε := by rwa [lt_div_iff₀' hC'] at hN
  exact absurd hI (not_le.2 this)

theorem tendsto_norm_coeff_cofinite_of_le_geometric {Om : Type u} [NormedField Om] {e : ℕ} (φ : MvPowerSeries (Fin e) Om) {B ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h : ∀ μ, ‖MvPowerSeries.coeff μ φ‖ ≤ B * ρ ^ μ.degree) :
    Filter.Tendsto (fun μ => ‖MvPowerSeries.coeff μ φ‖) Filter.cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (finite_setOf_le_norm_of_le_geometric (fun μ => MvPowerSeries.coeff μ φ) hρ0 hρ h ε hε).subset ?_
  intro μ hμ
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_norm, not_lt] at hμ ⊢
  exact hμ

theorem evalRestricted_eq_sum_evalTsum {Om : Type u} [NontriviallyNormedField Om] [IsUltrametricDist Om] [CompleteSpace Om]
    {e L : ℕ} (πo : Om) (hπo : ‖πo‖ < 1) (α : Fin L → Om) (f : Fin L → MvPowerSeries (Fin e) Om)
    (hf : ∀ l μ, ‖MvPowerSeries.coeff μ (f l)‖ ≤ 1) (W : Fin e → Om) (hW : ∀ b, ‖W b‖ ≤ 1) :
    Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.evalRestricted (fun μ => πo ^ μ.degree * ∑ l, α l * MvPowerSeries.coeff μ (f l) : MvPowerSeries (Fin e) Om) W =
      ∑ l, α l * Desingularization.NonarchimedeanAnalysis.evalTsum (fun b => πo * W b) (f l) := by
  set Ψ : MvPowerSeries (Fin e) Om := (fun μ => πo ^ μ.degree * ∑ l, α l * MvPowerSeries.coeff μ (f l))
    with hΨd
  have hΨ : Ψ = ∑ l, α l • Desingularization.LogResolution.AnalyticFrames.GenericExpansion.rescale πo (f l) := by
    refine MvPowerSeries.ext fun μ => ?_
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, Desingularization.LogResolution.AnalyticFrames.GenericExpansion.coeff_rescale]
    change πo ^ μ.degree * ∑ l, α l * MvPowerSeries.coeff μ (f l) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hR : ∀ l ∈ (Finset.univ : Finset (Fin L)), Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.LogResolution.AnalyticFrames.GenericExpansion.rescale πo (f l)) := by
    intro l _ ε hε
    refine finite_setOf_le_norm_of_le_geometric (fun μ => MvPowerSeries.coeff μ (Desingularization.LogResolution.AnalyticFrames.GenericExpansion.rescale πo (f l)))
      (norm_nonneg πo) hπo (B := 1) (fun μ => ?_) ε hε
    rw [Desingularization.LogResolution.AnalyticFrames.GenericExpansion.coeff_rescale, norm_mul, norm_pow, one_mul]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hf l μ)
  have hev : Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.evalRestricted Ψ W = Desingularization.NonarchimedeanAnalysis.evalTsum W Ψ := by
    show (∑' m : Fin e →₀ ℕ, MvPowerSeries.coeff m Ψ * ∏ i, W i ^ m i) =
      ∑' I, MvPowerSeries.coeff I Ψ * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval W I
    refine tsum_congr fun μ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [hev, hΨ, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul _ _ _ hW hR]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Desingularization.LogResolution.AnalyticFrames.GenericExpansion.evalTsum_mul_point_eq_evalTsum_rescale]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift
end

section

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift

section
variable {p : ℕ} (D : VisibilityData.{u} p)

lemma norm_gaussVar_eq_radius (b : Fin D.e'') : ‖D.Y b‖ = D.ρ' := by
  have hev : MvPolynomial.eval₂ D.emb D.Y (MvPolynomial.X b) = D.Y b := MvPolynomial.eval₂_X _ _ _
  apply le_antisymm
  · have := D.gauss_le (MvPolynomial.X b) D.ρ' (fun I => by
      rw [MvPolynomial.coeff_X]
      by_cases h : Finsupp.single b 1 = I
      · subst h; simp
      · simp [h, D.ρ'_pos.le])
    rwa [hev] at this
  · have := D.gauss_ge (MvPolynomial.X b) (Finsupp.single b 1)
    rw [hev, MvPolynomial.coeff_X] at this
    simpa using this

lemma norm_emb_pseudoUniformizer : ‖D.emb D.π'‖ = D.ρ' := by rw [D.emb_iso, D.π'_norm]

lemma emb_pseudoUniformizer_ne_zero : D.emb D.π' ≠ 0 := by
  intro h; have := norm_emb_pseudoUniformizer D; rw [h, norm_zero] at this; linarith [D.ρ'_pos]

noncomputable def gaussVar (b : Fin D.e'') : D.KbP := D.Y b / D.emb D.π'

lemma norm_gaussVar_eq_one (b : Fin D.e'') : ‖gaussVar D b‖ = 1 := by
  rw [gaussVar, norm_div, norm_gaussVar_eq_radius, norm_emb_pseudoUniformizer, div_self D.ρ'_pos.ne']

lemma finsupp_prod_pow_eq_pow_degree {σ : Type} {R : Type*} [CommMonoid R] (x : R) (I : σ →₀ ℕ) :
    (I.prod fun _ m => x ^ m) = x ^ I.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

noncomputable def taylorSeries : D.kst →+* MvPowerSeries (Fin D.e'') D.KbP :=
  (rescale (fun _ => D.emb D.π')).comp ((MvPowerSeries.map (D.emb.comp D.al)).comp D.tk)

lemma coeff_taylorSeries (c : D.kst) (I : Fin D.e'' →₀ ℕ) :
    coeff I (taylorSeries D c) = D.emb (D.π' ^ I.degree * D.al (coeff I (D.tk c))) := by
  simp only [taylorSeries, RingHom.comp_apply, coeff_rescale, coeff_map, finsupp_prod_pow_eq_pow_degree, map_mul, map_pow]

lemma norm_coeff_taylorSeries_le (c : D.kst) (I : Fin D.e'' →₀ ℕ) : ‖coeff I (taylorSeries D c)‖ ≤ D.ρ' ^ I.degree := by
  rw [coeff_taylorSeries, D.emb_iso, norm_mul, norm_pow, D.π'_norm]
  exact mul_le_of_le_one_right (pow_nonneg D.ρ'_pos.le _) (D.al_le _)

lemma isRestricted_of_le_geometric {f : MvPowerSeries (Fin D.e'') D.KbP} {C : ℝ}
    (h : ∀ I, ‖coeff I f‖ ≤ C * D.ρ' ^ I.degree) : Desingularization.NonarchimedeanAnalysis.IsRestricted f :=
  fun ε hε => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric D.ρ'_pos.le D.ρ'_lt h ε hε

lemma isRestricted_taylorSeries (c : D.kst) : Desingularization.NonarchimedeanAnalysis.IsRestricted (taylorSeries D c) :=
  isRestricted_of_le_geometric D (C := 1) fun I => by rw [one_mul]; exact norm_coeff_taylorSeries_le D c I

lemma norm_gaussVar_le_one (b : Fin D.e'') : ‖gaussVar D b‖ ≤ 1 := (norm_gaussVar_eq_one D b).le

noncomputable def taylorEval : D.kst →+* D.KbP where
  toFun c := Desingularization.NonarchimedeanAnalysis.evalTsum (gaussVar D) (taylorSeries D c)
  map_one' := by rw [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one _
  map_mul' x y := by
    rw [map_mul]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul (norm_gaussVar_le_one D) (isRestricted_taylorSeries D x) (isRestricted_taylorSeries D y)
  map_zero' := by rw [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero _
  map_add' x y := by
    rw [map_add]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add (norm_gaussVar_le_one D) (isRestricted_taylorSeries D x) (isRestricted_taylorSeries D y)

lemma taylorEval_eq_evalTsum (c : D.kst) : taylorEval D c = Desingularization.NonarchimedeanAnalysis.evalTsum (gaussVar D) (taylorSeries D c) := rfl

end

section
variable {p : ℕ} (D : VisibilityData.{u} p)

lemma isRestricted_of_finite_support {σ : Type} {P : Type u} [NormedField P] {f : MvPowerSeries σ P} (s : Finset (σ →₀ ℕ))
    (h : ∀ I ∉ s, coeff I f = 0) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := fun ε hε => by
  apply (s.finite_toSet).subset
  intro I hI
  by_contra hn
  have := h I hn
  simp only [Set.mem_ofPred_eq, this, norm_zero] at hI
  linarith

lemma evalTsum_X (a : Fin D.e'' → D.KbP) (b : Fin D.e'') :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (X b : MvPowerSeries (Fin D.e'') D.KbP) = a b := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single (Finsupp.single b 1) (fun I hI => by simp [coeff_X, hI])]
  simp [coeff_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]

lemma taylorEval_constantBasis (i : Fin D.e0) : taylorEval D (D.s0 i) = D.emb (D.al (D.s0 i)) := by
  have : taylorSeries D (D.s0 i) = C (D.emb (D.al (D.s0 i))) := by
    ext I; rw [coeff_taylorSeries, D.tk_s0, coeff_C, coeff_C]; split_ifs with h
    · subst h; simp
    · simp
  rw [taylorEval_eq_evalTsum, this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma taylorEval_movingBasis (b : Fin D.e'') : taylorEval D (D.ss b) = D.emb (D.al (D.ss b)) + D.Y b := by
  classical
  have hT : taylorSeries D (D.ss b) = C (D.emb (D.al (D.ss b))) + D.emb D.π' • (X b : MvPowerSeries _ D.KbP) := by
    ext I
    rw [coeff_taylorSeries, D.tk_ss]
    have hne : (0 : Fin D.e'' →₀ ℕ) ≠ Finsupp.single b 1 := by
      intro h; have := congrArg (fun f => f b) h; simp at this
    by_cases h0 : I = 0
    · subst h0
      simp [coeff_X, coeff_C, hne]
    · by_cases h1 : I = Finsupp.single b 1
      · subst h1; simp [coeff_X, coeff_C, Finsupp.degree_single, hne.symm]
      · simp [coeff_X, coeff_C, h0, h1]
  have hC : ∀ x : D.KbP, Desingularization.NonarchimedeanAnalysis.IsRestricted (C x : MvPowerSeries (Fin D.e'') D.KbP) := fun x =>
    isRestricted_of_finite_support {0} fun I hI => by simp at hI; simp [coeff_C, hI]
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (D.emb D.π' • (X b : MvPowerSeries (Fin D.e'') D.KbP)) :=
    isRestricted_of_finite_support {Finsupp.single b 1} fun I hI => by simp at hI; simp [coeff_X, hI]
  rw [taylorEval_eq_evalTsum, hT, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add (norm_gaussVar_le_one D) (hC _) hX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_smul (norm_gaussVar_le_one D), evalTsum_X, gaussVar, mul_div_cancel₀ _ (emb_pseudoUniformizer_ne_zero D)]

lemma norm_taylorEval_sub_anchor_le (c : D.kst) : ‖taylorEval D c - D.emb (D.al c)‖ ≤ D.ρ' := by
  classical
  have hC : Desingularization.NonarchimedeanAnalysis.IsRestricted (C (D.emb (D.al c)) : MvPowerSeries (Fin D.e'') D.KbP) :=
    isRestricted_of_finite_support {0} fun I hI => by simp at hI; simp [coeff_C, hI]
  rw [taylorEval_eq_evalTsum, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C (gaussVar D) (D.emb (D.al c)),
    ← Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub (norm_gaussVar_le_one D) (isRestricted_taylorSeries D c) hC, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le D.ρ'_pos.le fun I => ?_
  rw [norm_mul]
  have hm : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) I‖ ≤ 1 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one (norm_gaussVar_le_one D) I; rwa [one_pow] at this
  refine (mul_le_of_le_one_right (norm_nonneg _) hm).trans ?_
  rw [map_sub, coeff_C]
  by_cases h0 : I = 0
  · subst h0
    rw [if_pos rfl, coeff_taylorSeries]
    simp [coeff_zero_eq_constantCoeff_apply, D.tk_c, D.ρ'_pos.le]
  · rw [if_neg h0, sub_zero]
    refine (norm_coeff_taylorSeries_le D c I).trans (pow_le_of_le_one D.ρ'_pos.le D.ρ'_lt.le ?_)
    rwa [Ne, Finsupp.degree_eq_zero_iff]

lemma norm_taylorAnchor_sub_taylorEval_le_radius (c : D.kst) : ‖D.alP c - taylorEval D c‖ ≤ D.ρ' := by
  have : D.alP c - taylorEval D c = (D.alP c - D.emb (D.al c)) - (taylorEval D c - D.emb (D.al c)) := by ring
  rw [this, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (D.alP_le c) ?_)
  rw [norm_neg]; exact norm_taylorEval_sub_anchor_le D c

lemma taylorAnchor_elim_basis_eq_taylorEval (j : Fin D.e0 ⊕ Fin D.e'') : D.alP (Sum.elim D.s0 D.ss j) = taylorEval D (Sum.elim D.s0 D.ss j) := by
  rcases j with i | b
  · simp only [Sum.elim_inl]; rw [D.alP_s0, taylorEval_constantBasis]
  · simp only [Sum.elim_inr]; rw [D.alP_ss, taylorEval_movingBasis]

lemma norm_taylorAnchor_elim_basis_le_one (j : Fin D.e0 ⊕ Fin D.e'') : ‖D.alP (Sum.elim D.s0 D.ss j)‖ ≤ 1 := by
  rcases j with i | b
  · simp only [Sum.elim_inl]; rw [D.alP_s0, D.emb_iso]; exact D.al_le _
  · simp only [Sum.elim_inr]; rw [D.alP_ss]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [D.emb_iso]; exact D.al_le _
    · rw [norm_gaussVar_eq_radius]; exact D.ρ'_lt.le

lemma norm_taylorAnchor_sub_taylorEval_le_radius_pow [Fact p.Prime] [CharP D.Kb p] : ∀ (n : ℕ) (c : D.kst), ‖D.alP c - taylorEval D c‖ ≤ D.ρ' ^ (p ^ n) := by
  have : CharP D.KbP p := charP_of_injective_ringHom D.emb.injective p
  intro n
  induction n with
  | zero => intro c; rw [pow_zero, pow_one]; exact norm_taylorAnchor_sub_taylorEval_le_radius D c
  | succ n ih =>
    intro c
    obtain ⟨a, ha, -⟩ := D.pb c
    have hm : ∀ I : Fin D.e0 ⊕ Fin D.e'' → Fin p,
        D.alP (∏ i, Sum.elim D.s0 D.ss i ^ (I i : ℕ)) = taylorEval D (∏ i, Sum.elim D.s0 D.ss i ^ (I i : ℕ)) := by
      intro I; simp only [map_prod, map_pow, taylorAnchor_elim_basis_eq_taylorEval]
    have hm1 : ∀ I : Fin D.e0 ⊕ Fin D.e'' → Fin p, ‖D.alP (∏ i, Sum.elim D.s0 D.ss i ^ (I i : ℕ))‖ ≤ 1 := by
      intro I; simp only [map_prod, map_pow]
      exact Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.norm_prod_le_one _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation.norm_pow_le_one (norm_taylorAnchor_elim_basis_le_one D i) _
    rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg D.ρ'_pos.le _) fun I _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← hm I, ← mul_sub, ← sub_pow_char, norm_mul, norm_pow]
    calc ‖D.alP (∏ i, Sum.elim D.s0 D.ss i ^ (I i : ℕ))‖ * ‖D.alP (a I) - taylorEval D (a I)‖ ^ p
        ≤ 1 * (D.ρ' ^ (p ^ n)) ^ p :=
          mul_le_mul (hm1 I) (pow_le_pow_left₀ (norm_nonneg _) (ih (a I)) p) (by positivity) zero_le_one
      _ = D.ρ' ^ (p ^ (n + 1)) := by rw [one_mul, ← pow_mul, pow_succ]

theorem taylorAnchor_eq_taylorEval [Fact p.Prime] [CharP D.Kb p] (c : D.kst) : D.alP c = taylorEval D c := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle : ∀ n : ℕ, ‖D.alP c - taylorEval D c‖ ≤ D.ρ' ^ n := fun n =>
    (norm_taylorAnchor_sub_taylorEval_le_radius_pow D n c).trans (pow_le_pow_of_le_one D.ρ'_pos.le D.ρ'_lt.le (Nat.lt_pow_self hp).le)
  have h0 : ‖D.alP c - taylorEval D c‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one D.ρ'_pos.le D.ρ'_lt) (Filter.Eventually.of_forall hle)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end

section
variable {p : ℕ} (D : VisibilityData.{u} p)

lemma norm_tsum_lt_of_forall_lt {ι : Type*} {P : Type u} [NormedField P] [IsUltrametricDist P] (f : ι → P) {t : ℝ}
    (ht : 0 < t) (h : ∀ i, ‖f i‖ < t) (hfin : {i | t / 2 ≤ ‖f i‖}.Finite) : ‖∑' i, f i‖ < t := by
  classical
  obtain ⟨t', ht't, ht'0, ht'⟩ : ∃ t', t' < t ∧ 0 ≤ t' ∧ ∀ i, ‖f i‖ ≤ t' := by
    by_cases hM : hfin.toFinset.Nonempty
    · obtain ⟨i₀, hi₀, hmax⟩ := hfin.toFinset.exists_max_image (fun i => ‖f i‖) hM
      refine ⟨max ‖f i₀‖ (t / 2), max_lt (h i₀) (by linarith), le_max_of_le_right (by linarith), fun i => ?_⟩
      by_cases hi : t / 2 ≤ ‖f i‖
      · exact le_max_of_le_left (hmax i (by simpa using hi))
      · exact le_max_of_le_right (le_of_not_ge hi)
    · refine ⟨t / 2, by linarith, by linarith, fun i => ?_⟩
      by_contra hi
      exact hM ⟨i, by simpa using (le_of_not_ge hi)⟩
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le ht'0 ht').trans_lt ht't

lemma norm_monomialEval_gaussVar (I : Fin D.e'' →₀ ℕ) : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) I‖ = 1 := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, norm_prod]
  exact Finset.prod_eq_one fun b _ => by rw [norm_pow, norm_gaussVar_eq_one, one_pow]

lemma norm_coeff_le_norm_eval₂_gaussVar (F : MvPolynomial (Fin D.e'') D.Kb) (I : Fin D.e'' →₀ ℕ) :
    ‖F.coeff I‖ ≤ ‖MvPolynomial.eval₂ D.emb (gaussVar D) F‖ := by
  classical
  set F' : MvPolynomial (Fin D.e'') D.Kb :=
    ∑ J ∈ F.support, MvPolynomial.monomial J (F.coeff J * (D.π' ^ J.degree)⁻¹) with hF'
  have hπ0 : D.π' ≠ 0 := by intro h; have := D.π'_norm; rw [h, norm_zero] at this; linarith [D.ρ'_pos]
  have hev : MvPolynomial.eval₂ D.emb D.Y F' = MvPolynomial.eval₂ D.emb (gaussVar D) F := by
    conv_rhs => rw [F.as_sum]
    rw [hF', MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial, map_mul, map_inv₀, map_pow]
    have : (J.prod fun n e => gaussVar D n ^ e) = (J.prod fun n e => D.Y n ^ e) * (D.emb D.π' ^ J.degree)⁻¹ := by
      rw [← finsupp_prod_pow_eq_pow_degree]
      simp only [Finsupp.prod, gaussVar, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]
    rw [this]; ring
  have hc : F'.coeff I = F.coeff I * (D.π' ^ I.degree)⁻¹ := by
    rw [hF', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp h, zero_mul]
  have := D.gauss_ge F' I
  rw [hev, hc, norm_mul, norm_inv, norm_pow, D.π'_norm, mul_assoc,
    inv_mul_cancel₀ (pow_pos D.ρ'_pos _).ne', mul_one] at this
  exact this

lemma norm_coeff_le_norm_evalTsum_gaussVar (G : MvPowerSeries (Fin D.e'') D.KbP) (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (g : (Fin D.e'' →₀ ℕ) → D.Kb) (hg : ∀ I, coeff I G = D.emb (g I)) (μ : Fin D.e'' →₀ ℕ) :
    ‖coeff μ G‖ ≤ ‖Desingularization.NonarchimedeanAnalysis.evalTsum (gaussVar D) G‖ := by
  classical
  set t := ‖coeff μ G‖
  rcases (norm_nonneg (coeff μ G)).eq_or_lt with h0 | ht
  · rw [show t = 0 from h0.symm]; exact norm_nonneg _
  set s := (hG t ht).toFinset
  have hμ : μ ∈ s := by simp [s, t]
  have hsum := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.summable_coeff_mul_monomialEval (norm_gaussVar_le_one D) hG
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_subtype_compl s]
  set F : MvPolynomial (Fin D.e'') D.Kb := ∑ I ∈ s, MvPolynomial.monomial I (g I)
  have hfin : ∑ I ∈ s, coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) I = MvPolynomial.eval₂ D.emb (gaussVar D) F := by
    rw [MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MvPolynomial.eval₂_monomial, hg]; rfl
  have hcF : F.coeff μ = g μ := by
    rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq', if_pos hμ]
  have hge : t ≤ ‖∑ I ∈ s, coeff I G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) I‖ := by
    rw [hfin]; have := norm_coeff_le_norm_eval₂_gaussVar D F μ; rwa [hcF, ← D.emb_iso, ← hg] at this
  have htail : ‖∑' x : {x // x ∉ s}, coeff x.1 G * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) x.1‖ < t := by
    refine norm_tsum_lt_of_forall_lt _ ht (fun x => ?_) ?_
    · rw [norm_mul, norm_monomialEval_gaussVar, mul_one]
      by_contra hx; exact x.2 (by simpa [s] using le_of_not_gt hx)
    · refine ((hG (t / 2) (by linarith)).preimage Subtype.val_injective.injOn).subset ?_
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx ⊢
      rwa [norm_mul, norm_monomialEval_gaussVar, mul_one] at hx
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_max_of_le_left hge

end

section
variable {p : ℕ} (D : VisibilityData.{u} p) {L : ℕ} (a : Fin D.e'' → Fin L → D.Kb) (c : Fin L → D.kst)

noncomputable def coeffSum (i : Fin D.e'') (μ : Fin D.e'' →₀ ℕ) : D.Kb := ∑ l, a i l * D.al (coeff μ (D.tk (c l)))

noncomputable def phiSeries (i : Fin D.e'') : MvPowerSeries (Fin D.e'') D.KbP := ∑ l, D.emb (a i l) • taylorSeries D (c l)

def PhiResidueIndep : Prop := ∀ F : MvPolynomial (Fin D.e'') D.Kb, (∀ I, ‖F.coeff I‖ ≤ 1) → (∃ I, ‖F.coeff I‖ = 1) →
  ‖MvPolynomial.eval₂ D.emb (fun i => ∑ l, D.emb (a i l) * D.alP (c l)) F‖ = 1

lemma coeff_phiSeries (i : Fin D.e'') (μ : Fin D.e'' →₀ ℕ) :
    coeff μ (phiSeries D a c i) = D.emb (D.π' ^ μ.degree * coeffSum D a c i μ) := by
  rw [phiSeries, map_sum, coeffSum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_smul, coeff_taylorSeries, ← map_mul]; congr 1; ring

lemma norm_coeffSum_le_sum_norm (i : Fin D.e'') (μ : Fin D.e'' →₀ ℕ) : ‖coeffSum D a c i μ‖ ≤ ∑ l, ‖a i l‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => (norm_mul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (D.al_le _)))

lemma isRestricted_phiSeries (i : Fin D.e'') : Desingularization.NonarchimedeanAnalysis.IsRestricted (phiSeries D a c i) :=
  isRestricted_of_le_geometric D (C := ∑ l, ‖a i l‖) fun μ => by
    rw [coeff_phiSeries, D.emb_iso, norm_mul, norm_pow, D.π'_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_coeffSum_le_sum_norm D a c i μ) (pow_nonneg D.ρ'_pos.le _)

lemma sum_emb_mul_taylorAnchor_eq_evalTsum_phiSeries [Fact p.Prime] [CharP D.Kb p] (i : Fin D.e'') :
    ∑ l, D.emb (a i l) * D.alP (c l) = Desingularization.NonarchimedeanAnalysis.evalTsum (gaussVar D) (phiSeries D a c i) := by
  rw [phiSeries, Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.evalTsum_sum_smul Finset.univ _ _ (norm_gaussVar_le_one D) (fun l _ => isRestricted_taylorSeries D _)]
  simp only [taylorAnchor_eq_taylorEval, taylorEval_eq_evalTsum]

lemma norm_sum_emb_mul_taylorAnchor_eq_one (hΦ : PhiResidueIndep D a c) (i : Fin D.e'') : ‖∑ l, D.emb (a i l) * D.alP (c l)‖ = 1 := by
  classical
  have := hΦ (MvPolynomial.X i) (fun I => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X]; simp⟩
  rwa [MvPolynomial.eval₂_X] at this

lemma norm_pseudoUniformizer_pow_mul_coeffSum_le_one [Fact p.Prime] [CharP D.Kb p] (hΦ : PhiResidueIndep D a c) (i : Fin D.e'') (μ : Fin D.e'' →₀ ℕ) :
    ‖D.π' ^ μ.degree * coeffSum D a c i μ‖ ≤ 1 := by
  have := norm_coeff_le_norm_evalTsum_gaussVar D (phiSeries D a c i) (isRestricted_phiSeries D a c i) _ (coeff_phiSeries D a c i) μ
  rwa [coeff_phiSeries, D.emb_iso, ← sum_emb_mul_taylorAnchor_eq_evalTsum_phiSeries, norm_sum_emb_mul_taylorAnchor_eq_one D a c hΦ] at this

end

section
open Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
variable {p : ℕ} (D : VisibilityData.{u} p) {L : ℕ} (a : Fin D.e'' → Fin L → D.Kb) (c : Fin L → D.kst)
  {Om : Type u} [NormedField Om] [IsUltrametricDist Om]
  (ξ : D.Kb →+* Om) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (F₁ : Subfield Om) (hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1)

include hF in
lemma norm_le_one_of_mem {x : Om} (hx : x ∈ F₁) : ‖x‖ ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  · exact (hF x hx h0).le

noncomputable def residueLift (x : liftableResidues ξ hξ F₁ hF) : D.Kb := Classical.choose (mem_liftableResidues_iff.mp x.2)

lemma norm_residueLift_le_one (x : liftableResidues ξ hξ F₁ hF) : ‖residueLift D ξ hξ F₁ hF x‖ ≤ 1 := (Classical.choose_spec (mem_liftableResidues_iff.mp x.2)).1

lemma residueOfNormLeOne_map_residueLift (x : liftableResidues ξ hξ F₁ hF) : residueOfNormLeOne (ξ (residueLift D ξ hξ F₁ hF x)) = residueOfNormLeOne (((x : F₁) : Om)) := by
  have h := (Classical.choose_spec (mem_liftableResidues_iff.mp x.2)).2
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one (by rw [hξ]; exact norm_residueLift_le_one D ξ hξ F₁ hF x) (norm_le_one_of_mem F₁ hF (x : F₁).2) ?_
  rw [norm_sub_rev]; exact h

include hξ in
lemma residueOfNormLeOne_emb_eq_of_eq {u v : D.Kb} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (h : residueOfNormLeOne (ξ u) = residueOfNormLeOne (ξ v)) :
    residueOfNormLeOne (D.emb u) = residueOfNormLeOne (D.emb v) := by
  rw [residueOfNormLeOne_eq_iff (by rw [hξ]; exact hu) (by rw [hξ]; exact hv), ← map_sub, hξ] at h
  rw [residueOfNormLeOne_eq_iff (by rw [D.emb_iso]; exact hu) (by rw [D.emb_iso]; exact hv), ← map_sub, D.emb_iso]
  exact h

noncomputable def residueLiftHom : liftableResidues ξ hξ F₁ hF →+* Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP where
  toFun x := residueOfNormLeOne (D.emb (residueLift D ξ hξ F₁ hF x))
  map_one' := by
    rw [← residueOfNormLeOne_one, ← map_one D.emb]
    refine residueOfNormLeOne_emb_eq_of_eq D ξ hξ (norm_residueLift_le_one D ξ hξ F₁ hF 1) (by simp) ?_
    rw [residueOfNormLeOne_map_residueLift, map_one]; try simp
  map_mul' x y := by
    have hx := norm_residueLift_le_one D ξ hξ F₁ hF x; have hy := norm_residueLift_le_one D ξ hξ F₁ hF y
    rw [← residueOfNormLeOne_mul (by rw [D.emb_iso]; exact hx) (by rw [D.emb_iso]; exact hy), ← map_mul]
    refine residueOfNormLeOne_emb_eq_of_eq D ξ hξ (norm_residueLift_le_one D ξ hξ F₁ hF _) (by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy) ?_
    rw [residueOfNormLeOne_map_residueLift, map_mul, residueOfNormLeOne_mul (by rw [hξ]; exact hx) (by rw [hξ]; exact hy), residueOfNormLeOne_map_residueLift, residueOfNormLeOne_map_residueLift,
      ← residueOfNormLeOne_mul (norm_le_one_of_mem F₁ hF (x : F₁).2) (norm_le_one_of_mem F₁ hF (y : F₁).2)]
    try simp
  map_zero' := by
    rw [← residueOfNormLeOne_zero, ← map_zero D.emb]
    refine residueOfNormLeOne_emb_eq_of_eq D ξ hξ (norm_residueLift_le_one D ξ hξ F₁ hF 0) (by simp) ?_
    rw [residueOfNormLeOne_map_residueLift, map_zero]; try simp
  map_add' x y := by
    have hx := norm_residueLift_le_one D ξ hξ F₁ hF x; have hy := norm_residueLift_le_one D ξ hξ F₁ hF y
    rw [← residueOfNormLeOne_add (by rw [D.emb_iso]; exact hx) (by rw [D.emb_iso]; exact hy), ← map_add]
    refine residueOfNormLeOne_emb_eq_of_eq D ξ hξ (norm_residueLift_le_one D ξ hξ F₁ hF _) (norm_add_le_one hx hy) ?_
    rw [residueOfNormLeOne_map_residueLift, map_add, residueOfNormLeOne_add (by rw [hξ]; exact hx) (by rw [hξ]; exact hy), residueOfNormLeOne_map_residueLift, residueOfNormLeOne_map_residueLift,
      ← residueOfNormLeOne_add (norm_le_one_of_mem F₁ hF (x : F₁).2) (norm_le_one_of_mem F₁ hF (y : F₁).2)]
    try simp

lemma residueLiftHom_apply (x : liftableResidues ξ hξ F₁ hF) : residueLiftHom D ξ hξ F₁ hF x = residueOfNormLeOne (D.emb (residueLift D ξ hξ F₁ hF x)) := rfl

end

section
open Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
variable {p : ℕ} (D : VisibilityData.{u} p) {L : ℕ} (a : Fin D.e'' → Fin L → D.Kb) (c : Fin L → D.kst)
  {Om : Type u} [NormedField Om] [IsUltrametricDist Om]
  (ξ : D.Kb →+* Om) (hξ : ∀ x, ‖ξ x‖ = ‖x‖) (F₁ : Subfield Om) (hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1)

noncomputable def residueEval : MvPolynomial (Fin D.e'') (liftableResidues ξ hξ F₁ hF) →+* Desingularization.NonarchimedeanAnalysis.NormResidueField D.KbP :=
  MvPolynomial.eval₂Hom (residueLiftHom D ξ hξ F₁ hF) (fun b => residueOfNormLeOne (gaussVar D b))

lemma residueEval_eq_of_norm_coeff_sub_lt_one [Fact p.Prime] [CharP D.Kb p] (hΦ : PhiResidueIndep D a c) (i : Fin D.e'')
    (Q : MvPolynomial (Fin D.e'') (liftableResidues ξ hξ F₁ hF))
    (hQ : ∀ μ, ‖(((Q.coeff μ : liftableResidues ξ hξ F₁ hF) : F₁) : Om) - ξ (D.π' ^ μ.degree * coeffSum D a c i μ)‖ < 1) :
    residueEval D ξ hξ F₁ hF Q = residueOfNormLeOne (∑ l, D.emb (a i l) * D.alP (c l)) := by
  classical
  set w : (Fin D.e'' →₀ ℕ) → D.Kb := fun μ => D.π' ^ μ.degree * coeffSum D a c i μ with hw
  have hw1 : ∀ μ, ‖w μ‖ ≤ 1 := norm_pseudoUniformizer_pow_mul_coeffSum_le_one D a c hΦ i
  set S := Q.support
  have hth : ∀ μ, residueLiftHom D ξ hξ F₁ hF (Q.coeff μ) = residueOfNormLeOne (D.emb (w μ)) := by
    intro μ
    rw [residueLiftHom_apply]
    refine residueOfNormLeOne_emb_eq_of_eq D ξ hξ (norm_residueLift_le_one D ξ hξ F₁ hF _) (hw1 μ) ?_
    rw [residueOfNormLeOne_map_residueLift]
    exact residueOfNormLeOne_eq_of_norm_sub_lt_one (norm_le_one_of_mem F₁ hF ((Q.coeff μ : liftableResidues ξ hξ F₁ hF) : F₁).2) (by rw [hξ]; exact hw1 μ) (hQ μ)
  have h1 : residueEval D ξ hξ F₁ hF Q = residueOfNormLeOne (∑ μ ∈ S, D.emb (w μ) * μ.prod (fun b n => gaussVar D b ^ n)) := by
    rw [residueOfNormLeOne_sum_mul_prod_pow _ _ _ (fun μ _ => by rw [D.emb_iso]; exact hw1 μ) (norm_gaussVar_le_one D)]
    rw [residueEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [hth]; rfl
  rw [h1, sum_emb_mul_taylorAnchor_eq_evalTsum_phiSeries D a c i]
  have hsum := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.summable_coeff_mul_monomialEval (norm_gaussVar_le_one D) (isRestricted_phiSeries D a c i)
  have hfinS : ∑ μ ∈ S, D.emb (w μ) * μ.prod (fun b n => gaussVar D b ^ n) =
      ∑ μ ∈ S, coeff μ (phiSeries D a c i) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) μ := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [coeff_phiSeries]; rfl
  have hle1 : ‖∑ μ ∈ S, coeff μ (phiSeries D a c i) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) μ‖ ≤ 1 :=
    norm_sum_le_one _ _ fun μ _ => by
      rw [norm_mul, norm_monomialEval_gaussVar, mul_one, coeff_phiSeries, D.emb_iso]; exact hw1 μ
  have htail : ‖∑' x : {x // x ∉ S}, coeff x.1 (phiSeries D a c i) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (gaussVar D) x.1‖ < 1 := by
    refine norm_tsum_lt_of_forall_lt _ one_pos (fun x => ?_) ?_
    · rw [norm_mul, norm_monomialEval_gaussVar, mul_one, coeff_phiSeries, D.emb_iso]
      have := hQ x.1
      rw [MvPolynomial.notMem_support_iff.mp x.2] at this
      simpa [hξ] using this
    · refine ((isRestricted_phiSeries D a c i (1 / 2) (by norm_num)).preimage Subtype.val_injective.injOn).subset ?_
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hx ⊢
      rwa [norm_mul, norm_monomialEval_gaussVar, mul_one] at hx
  rw [hfinS, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_subtype_compl S]
  refine residueOfNormLeOne_eq_of_norm_sub_lt_one hle1 ?_ ?_
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hle1 htail.le)
  · rw [sub_add_cancel_left, norm_neg]; exact htail

theorem algebraicIndependent_of_norm_coeff_sub_lt_one [Fact p.Prime] [CharP D.Kb p] (hΦ : PhiResidueIndep D a c)
    (Q : Fin D.e'' → MvPolynomial (Fin D.e'') (liftableResidues ξ hξ F₁ hF))
    (hQ : ∀ i μ, ‖((((Q i).coeff μ : liftableResidues ξ hξ F₁ hF) : F₁) : Om) - ξ (D.π' ^ μ.degree * coeffSum D a c i μ)‖ < 1) :
    AlgebraicIndependent (liftableResidues ξ hξ F₁ hF) Q := by
  classical
  rw [algebraicIndependent_iff]
  intro G hG
  by_contra hG0
  set Φv : Fin D.e'' → D.KbP := fun i => ∑ l, D.emb (a i l) * D.alP (c l) with hΦv
  set F : MvPolynomial (Fin D.e'') D.Kb :=
    ∑ ν ∈ G.support, MvPolynomial.monomial ν (residueLift D ξ hξ F₁ hF (G.coeff ν)) with hFdef
  have hcF : ∀ ν, F.coeff ν = if ν ∈ G.support then residueLift D ξ hξ F₁ hF (G.coeff ν) else 0 := by
    intro ν; rw [hFdef, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hF1 : ∀ I, ‖F.coeff I‖ ≤ 1 := fun I => by
    rw [hcF]; split_ifs
    · exact norm_residueLift_le_one D ξ hξ F₁ hF _
    · simp
  have hFp : ∃ I, ‖F.coeff I‖ = 1 := by
    obtain ⟨ν, hν'⟩ := MvPolynomial.ne_zero_iff.mp hG0
    have hν : ν ∈ G.support := MvPolynomial.mem_support_iff.mpr hν'
    refine ⟨ν, ?_⟩
    rw [hcF, if_pos hν]
    have hne : ((G.coeff ν : liftableResidues ξ hξ F₁ hF) : F₁) ≠ 0 := by
      intro h; exact (MvPolynomial.mem_support_iff.mp hν) (Subtype.ext (by simpa using h))
    have h1 : ‖(((G.coeff ν : liftableResidues ξ hξ F₁ hF) : F₁) : Om)‖ = 1 :=
      hF _ ((G.coeff ν : liftableResidues ξ hξ F₁ hF) : F₁).2 (by simpa using hne)
    have h2 := (Classical.choose_spec (mem_liftableResidues_iff.mp (G.coeff ν).2)).2
    rw [← hξ]
    exact norm_eq_one_of_norm_sub_lt_one h1 (by rw [hξ]; exact norm_residueLift_le_one D ξ hξ F₁ hF _) h2
  have hnorm := hΦ F hF1 hFp
  have hΦ1 : ∀ i, ‖Φv i‖ ≤ 1 := fun i => (norm_sum_emb_mul_taylorAnchor_eq_one D a c hΦ i).le
  have hrs : residueOfNormLeOne (MvPolynomial.eval₂ D.emb Φv F) = residueEval D ξ hξ F₁ hF (MvPolynomial.aeval Q G) := by
    have e1 : MvPolynomial.eval₂ D.emb Φv F =
        ∑ ν ∈ G.support, D.emb (residueLift D ξ hξ F₁ hF (G.coeff ν)) * ν.prod (fun i n => Φv i ^ n) := by
      rw [hFdef, MvPolynomial.eval₂_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [MvPolynomial.eval₂_monomial]
    rw [e1, residueOfNormLeOne_sum_mul_prod_pow _ _ _ (fun ν _ => by rw [D.emb_iso]; exact norm_residueLift_le_one D ξ hξ F₁ hF _) hΦ1,
      MvPolynomial.aeval_def, residueEval, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    · simp [residueLiftHom_apply]
    · rw [Finsupp.prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      exact (residueEval_eq_of_norm_coeff_sub_lt_one D a c ξ hξ F₁ hF hΦ i (Q i) (hQ i)).symm
  rw [hG, map_zero, residueOfNormLeOne_eq_zero_iff (by rw [hnorm])] at hrs
  linarith

end

section
open Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation

theorem taylorSystem_solutions_finite : TaylorSystemSolutionsFinite.{u} := by
  classical
  intro p _ D hc K1P ρ'' _ L a c hΦ Om _ _ _ _ ξ ξ' y hξ hξ' hclose hy1 hyind
  have hΦ' : PhiResidueIndep D a c := hΦ
  letI : NontriviallyNormedField Om := { (inferInstance : NormedField Om) with
    non_trivial := ⟨(ξ D.π')⁻¹, by
      rw [norm_inv, hξ, D.π'_norm]; exact (one_lt_inv₀ D.ρ'_pos).mpr D.ρ'_lt⟩ }
  obtain ⟨F₁, -, hF₁⟩ := Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.triviallyValuedLeCoefficientField_of_isAlgClosed (Ω := Om) (ξ.comp D.al).fieldRange (by
    rintro x ⟨z, rfl⟩ hx
    have hz : z ≠ 0 := by rintro rfl; simp at hx
    have h1 : ‖(ξ.comp D.al) z‖ ≤ 1 := by simp only [RingHom.comp_apply]; rw [hξ]; exact D.al_le z
    have h2 : ‖((ξ.comp D.al) z)⁻¹‖ ≤ 1 := by
      rw [← map_inv₀]; simp only [RingHom.comp_apply]; rw [hξ]; exact D.al_le _
    rw [norm_inv] at h2
    have hpos : 0 < ‖(ξ.comp D.al) z‖ := norm_pos_iff.mpr hx
    exact le_antisymm h1 (by rwa [inv_le_one₀ hpos] at h2))
  have hF : ∀ x ∈ F₁, x ≠ 0 → ‖x‖ = 1 := hF₁.1
  choose! lf hlf using hF₁.2
  set k0 := liftableResidues ξ hξ F₁ hF
  set πo : Om := ξ' D.π' with hπo
  have hπon : ‖πo‖ = D.ρ' := by rw [hπo, hξ', D.π'_norm]
  set w : Fin D.e'' → (Fin D.e'' →₀ ℕ) → D.Kb := fun i μ => D.π' ^ μ.degree * coeffSum D a c i μ with hw
  have hw1 : ∀ i μ, ‖w i μ‖ ≤ 1 := fun i μ => norm_pseudoUniformizer_pow_mul_coeffSum_le_one D a c hΦ' i μ
  set Ψ : Fin D.e'' → MvPowerSeries (Fin D.e'') Om := fun i =>
    (fun μ => πo ^ μ.degree * ∑ l, ξ' (a i l) * coeff μ (MvPowerSeries.map (ξ'.comp D.al) (D.tk (c l))) :
      MvPowerSeries (Fin D.e'') Om) with hΨ
  have hΨc : ∀ i μ, coeff μ (Ψ i) = ξ' (w i μ) := by
    intro i μ
    show πo ^ μ.degree * _ = _
    simp only [hw, coeffSum, map_mul, map_pow, map_sum, coeff_map, RingHom.comp_apply, hπo]
  have hΨ1 : ∀ i μ, ‖coeff μ (Ψ i)‖ ≤ 1 := fun i μ => by rw [hΨc, hξ']; exact hw1 i μ
  have hΨgeom : ∀ i μ, ‖coeff μ (Ψ i)‖ ≤ (∑ l, ‖a i l‖) * D.ρ' ^ μ.degree := fun i μ => by
    rw [hΨc, hξ', hw, norm_mul, norm_pow, D.π'_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_coeffSum_le_sum_norm D a c i μ) (pow_nonneg D.ρ'_pos.le _)
  have hTfin : ∀ i, {μ | (1 : ℝ) ≤ ‖coeff μ (Ψ i)‖}.Finite := fun i =>
    finite_setOf_le_norm_of_le_geometric (fun μ => coeff μ (Ψ i)) D.ρ'_pos.le D.ρ'_lt (hΨgeom i) 1 one_pos
  have hmem : ∀ i μ, ‖lf (coeff μ (Ψ i)) - ξ (w i μ)‖ < 1 := by
    intro i μ
    have h1 := (hlf _ (hΨ1 i μ)).2
    have h2 : ‖ξ' (w i μ) - ξ (w i μ)‖ < 1 := by
      by_cases h0 : w i μ = 0
      · simp [h0]
      · exact (hclose _ h0).trans_le (hw1 i μ)
    have : lf (coeff μ (Ψ i)) - ξ (w i μ) = -(coeff μ (Ψ i) - lf (coeff μ (Ψ i))) + (ξ' (w i μ) - ξ (w i μ)) := by
      rw [hΨc]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h2)
    rw [norm_neg]; exact h1
  let qc : Fin D.e'' → (Fin D.e'' →₀ ℕ) → k0 := fun i μ =>
    ⟨⟨lf (coeff μ (Ψ i)), (hlf _ (hΨ1 i μ)).1⟩, mem_liftableResidues_iff.mpr ⟨w i μ, hw1 i μ, hmem i μ⟩⟩
  let Q : Fin D.e'' → MvPolynomial (Fin D.e'') k0 := fun i =>
    ∑ μ ∈ (hTfin i).toFinset, MvPolynomial.monomial μ (qc i μ)
  have hQc : ∀ i μ, (Q i).coeff μ = if μ ∈ (hTfin i).toFinset then qc i μ else 0 := by
    intro i μ; simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hQ : ∀ i μ, ‖((((Q i).coeff μ : k0) : F₁) : Om) - ξ (D.π' ^ μ.degree * coeffSum D a c i μ)‖ < 1 := by
    intro i μ
    rw [hQc]
    split_ifs with hμ
    · exact hmem i μ
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
      rw [hΨc, hξ'] at hμ
      simp only [ZeroMemClass.coe_zero, zero_sub, norm_neg, hξ]
      exact hμ
  have hQind : AlgebraicIndependent k0 Q := algebraicIndependent_of_norm_coeff_sub_lt_one D a c ξ hξ F₁ hF hΦ' Q hQ
  let P : Fin D.e'' → MvPolynomial (Fin D.e'') F₁ := fun i => MvPolynomial.map (algebraMap k0 F₁) (Q i)
  have hPind : AlgebraicIndependent F₁ P := algebraicIndependent_map_of_algebraicIndependent Q hQind
  have hPk : ∀ i m, MvPolynomial.coeff m (P i) ∈ k0 := fun i m => by
    simp only [P, MvPolynomial.coeff_map]; exact ((Q i).coeff m).2
  have hred : ∀ i, Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.ReducesToPolynomial F₁ (Ψ i) (P i) := by
    intro i m
    simp only [P, MvPolynomial.coeff_map]
    show ‖coeff m (Ψ i) - (((Q i).coeff m : k0) : F₁)‖ < 1
    rw [hQc]
    split_ifs with hμ
    · exact (hlf _ (hΨ1 i m)).2
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hμ
      simpa using hμ
  have hres : ∀ i, Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.IsIntegralRestricted (Ψ i) := fun i =>
    ⟨hΨ1 i, tendsto_norm_coeff_cofinite_of_le_geometric (Ψ i) D.ρ'_pos.le D.ρ'_lt (hΨgeom i)⟩
  let ybar : Fin D.e'' → F₁ := fun b => ⟨lf (y b), (hlf _ (hy1 b)).1⟩
  have hyb : ∀ b, ‖y b - (ybar b : Om)‖ < 1 := fun b => (hlf _ (hy1 b)).2
  have hyind' : AlgebraicIndependent k0 ybar := algebraicIndependent_of_norm_eval_eq_one ξ hξ F₁ hF y ybar hy1 hyb hyind
  obtain ⟨hfin, hne⟩ := Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.restrictedSystemFiberFiniteNonempty_of_isAlgClosed_complete F₁ hF₁ D.e'' Ψ P y k0 hres hred hPk hPind ⟨ybar, hyb, hyind'⟩
  have hπo0 : πo ≠ 0 := by intro h; rw [h, norm_zero] at hπon; linarith [D.ρ'_pos]
  have hev : ∀ i (W : Fin D.e'' → Om), (∀ b, ‖W b‖ ≤ 1) →
      Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.evalRestricted (Ψ i) W = ∑ l, ξ' (a i l) * Desingularization.NonarchimedeanAnalysis.evalTsum (fun b => πo * W b)
        (MvPowerSeries.map (ξ'.comp D.al) (D.tk (c l))) := fun i W hW =>
    evalRestricted_eq_sum_evalTsum πo (by rw [hπon]; exact D.ρ'_lt) (fun l => ξ' (a i l))
      (fun l => MvPowerSeries.map (ξ'.comp D.al) (D.tk (c l)))
      (fun l μ => by rw [coeff_map, RingHom.comp_apply, hξ']; exact D.al_le _) W hW
  intro S
  have hS : S = (fun W : Fin D.e'' → Om => fun b => πo * W b) ''
      {Y : Fin D.e'' → Om | (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ i, Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.evalRestricted (Ψ i) Y = y i} := by
    ext Yv
    constructor
    · rintro ⟨hYn, hYe⟩
      refine ⟨fun b => Yv b / πo, ⟨fun b => ?_, fun i => ?_⟩, ?_⟩
      · rw [norm_div, hπon, div_le_one D.ρ'_pos]; exact hYn b
      · have hW : ∀ b, ‖Yv b / πo‖ ≤ 1 := fun b => by
          rw [norm_div, hπon, div_le_one D.ρ'_pos]; exact hYn b
        rw [hev i _ hW]
        simp only [mul_div_cancel₀ _ hπo0]
        exact hYe i
      · funext b; exact mul_div_cancel₀ _ hπo0
    · rintro ⟨W, ⟨hWn, hWe⟩, rfl⟩
      refine ⟨fun b => ?_, fun i => ?_⟩
      · rw [norm_mul, hπon]; exact mul_le_of_le_one_right D.ρ'_pos.le (hWn b)
      · rw [← hev i W hWn]; exact hWe i
  rw [hS]
  exact ⟨hfin.image _, hne.image _⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.TaylorResidueLift
end

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
theorem taylorSystemSolutionsFinite : TaylorSystemSolutionsFinite.{u} := TaylorResidueLift.taylorSystem_solutions_finite
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
