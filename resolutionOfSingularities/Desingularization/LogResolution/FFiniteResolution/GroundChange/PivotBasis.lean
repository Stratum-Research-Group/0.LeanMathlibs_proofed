import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationIdeal
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WeightedTateMembership
import Desingularization.LogResolution.OrthonormalPBasis.FrameDistanceBound
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeries
import Desingularization.OrthogonalPBasis.CompletionPBasis
universe u

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {k : Type u} [Field k]

def HasPivotBasis {σ : Type*} (V : Submodule k (MvPolynomial σ k)) : Prop :=
  ∃ (d : ℕ) (G : Fin d → MvPolynomial σ k) (β : Fin d → σ →₀ ℕ),
    (∀ s, G s ∈ V) ∧ (∀ s s', MvPolynomial.coeff (β s') (G s) = if s = s' then 1 else 0) ∧
    ∀ Q ∈ V, Q = ∑ s, MvPolynomial.coeff (β s) Q • G s

lemma hasPivotBasis_bot {σ : Type*} : HasPivotBasis (⊥ : Submodule k (MvPolynomial σ k)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0,
    fun Q hQ => by rw [Submodule.mem_bot] at hQ; simp [hQ]⟩

theorem hasPivotBasis_of_finrank_le {σ : Type*} : ∀ (n : ℕ) (V : Submodule k (MvPolynomial σ k)),
    FiniteDimensional k V → Module.finrank k V ≤ n → HasPivotBasis V := by
  intro n
  induction n with
  | zero =>
    intro V _ h
    have : V = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h)
    subst this; exact hasPivotBasis_bot
  | succ n ih =>
    intro V hV hn
    by_cases hb : V = ⊥
    · subst hb; exact hasPivotBasis_bot
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hsupp : v.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
    obtain ⟨β, hβ⟩ := hsupp
    have hc0 : MvPolynomial.coeff β v ≠ 0 := (MvPolynomial.mem_support_iff).1 hβ
    set c := MvPolynomial.coeff β v with hc
    let v₀ := c⁻¹ • v
    have hv₀V : v₀ ∈ V := V.smul_mem _ hvV
    have hv₀β : MvPolynomial.coeff β v₀ = 1 := by
      simp [v₀, MvPolynomial.coeff_smul, ← hc, inv_mul_cancel₀ hc0]
    let V' : Submodule k (MvPolynomial σ k) := V ⊓ LinearMap.ker (MvPolynomial.lcoeff k β)
    have hlt : V' < V := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      have : v₀ ∈ V' := h ▸ hv₀V
      have := (Submodule.mem_inf.1 this).2
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, hv₀β] at this
      exact one_ne_zero this
    have hV' : FiniteDimensional k V' := Submodule.finiteDimensional_of_le inf_le_left
    have hr := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨d, G, β', hGV, hGp, hGsp⟩ := ih V' hV' (by omega)
    have hGβ : ∀ s, MvPolynomial.coeff β (G s) = 0 := fun s => by
      have := (Submodule.mem_inf.1 (hGV s)).2
      rwa [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at this
    let v₁ := v₀ - ∑ s, MvPolynomial.coeff (β' s) v₀ • G s
    have hv₁V : v₁ ∈ V := V.sub_mem hv₀V (V.sum_mem fun s _ =>
      V.smul_mem _ (Submodule.mem_inf.1 (hGV s)).1)
    have hcoef : ∀ α, MvPolynomial.coeff α v₁ =
        MvPolynomial.coeff α v₀ - ∑ s, MvPolynomial.coeff (β' s) v₀ * MvPolynomial.coeff α (G s) := by
      intro α; simp [v₁, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
    have hv₁β : MvPolynomial.coeff β v₁ = 1 := by rw [hcoef]; simp [hGβ, hv₀β]
    have hv₁β' : ∀ t, MvPolynomial.coeff (β' t) v₁ = 0 := by
      intro t; rw [hcoef]; simp [hGp]
    refine ⟨d + 1, Fin.cons v₁ G, Fin.cons β β', ?_, ?_, ?_⟩
    · intro s; refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hv₁V
      · simpa using (Submodule.mem_inf.1 (hGV s)).1
    · intro s s'
      refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun s' => ?_) s'
      · simp [hv₁β]
      · simp [hv₁β', (Fin.succ_ne_zero s').symm]
      · simp [hGβ, Fin.succ_ne_zero s]
      · simp [hGp, Fin.succ_inj]
    · intro Q hQ
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      set q := MvPolynomial.coeff β Q
      have hQ' : Q - q • v₁ ∈ V' := by
        refine Submodule.mem_inf.2 ⟨V.sub_mem hQ (V.smul_mem _ hv₁V), ?_⟩
        rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sub,
          MvPolynomial.coeff_smul, hv₁β]
        simp [q]
      have := hGsp _ hQ'
      have e2 : ∀ s, MvPolynomial.coeff (β' s) (Q - q • v₁) = MvPolynomial.coeff (β' s) Q := fun s => by
        simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, hv₁β']
      simp only [e2] at this
      rw [← this]; abel

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

lemma isRestricted_zero {σ : Type} : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ E) := fun δ hδ =>
  Set.finite_empty.subset fun I hI => by
    have : δ ≤ ‖MvPowerSeries.coeff I (0 : MvPowerSeries σ E)‖ := hI
    simp at this; linarith

lemma isReduction_zero {σ : Type} : Desingularization.NonarchimedeanAnalysis.IsReduction (0 : MvPowerSeries σ E) 0 := fun I =>
  ⟨0, by simp, by simp⟩

lemma isReduction_add {σ : Type} {x y : MvPowerSeries σ E} {Gx Gy : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (hx : Desingularization.NonarchimedeanAnalysis.IsReduction x Gx) (hy : Desingularization.NonarchimedeanAnalysis.IsReduction y Gy) : Desingularization.NonarchimedeanAnalysis.IsReduction (x + y) (Gx + Gy) := fun I => by
  obtain ⟨a, ha, hb⟩ := hx I
  obtain ⟨a', ha', hb'⟩ := hy I
  refine ⟨a + a', ?_, ?_⟩
  · simp [ha, ha']
  · rw [map_add, hb, hb', MvPolynomial.coeff_add_apply]

lemma isReduction_C_mul {σ : Type} {x : MvPowerSeries σ E} {Gx : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (hx : Desingularization.NonarchimedeanAnalysis.IsReduction x Gx) (c : (NormedField.valuation (K := E)).valuationSubring) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (MvPowerSeries.C (c : E) * x) (IsLocalRing.residue _ c • Gx) := fun I => by
  obtain ⟨a, ha, hb⟩ := hx I
  refine ⟨c * a, ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul]; simp [ha]
  · rw [map_mul, hb, MvPolynomial.coeff_smul, smul_eq_mul]

lemma coeffNormLeOne_add {σ : Type} {x y : MvPowerSeries σ E} (hx : CoeffNormLeOne x) (hy : CoeffNormLeOne y) : CoeffNormLeOne (x + y) :=
  fun I => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx I) (hy I))

lemma memIdealRelationsAtZeroWithUnit_zero : F.MemIdealRelationsAtZeroWithUnit 0 :=
  ⟨fun _ => 0, 0, fun _ => isRestricted_zero, isRestricted_zero, by simp⟩

lemma memIdealRelationsAtZeroWithUnit_add {x y : MvPowerSeries (Fin F.m) E} (hx : F.MemIdealRelationsAtZeroWithUnit x) (hy : F.MemIdealRelationsAtZeroWithUnit y) :
    F.MemIdealRelationsAtZeroWithUnit (x + y) := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hx
  obtain ⟨q', q0', hq', hq0', rfl⟩ := hy
  refine ⟨fun i => q i + q' i, q0 + q0', fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (hq i) (hq' i),
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add hq0 hq0', ?_⟩
  simp only [add_mul, Finset.sum_add_distrib]; ring

lemma memIdealRelationsAtZeroWithUnit_C_mul (c : E) {x : MvPowerSeries (Fin F.m) E} (hx : F.MemIdealRelationsAtZeroWithUnit x) :
    F.MemIdealRelationsAtZeroWithUnit (MvPowerSeries.C c * x) := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hx
  refine ⟨fun i => MvPowerSeries.C c * q i, MvPowerSeries.C c * q0,
    fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c) (hq i),
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c) hq0, ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

lemma mem_reducedIdeal_of_mem_span (h : F.ReducedIdealEqWithUnit) {Q : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (hQ : Q ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.Ibar) : Q ∈ F.Ibar := by
  induction hQ using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine (h 0).2 ⟨by simp, 0, fun I => by simp, isRestricted_zero, memIdealRelationsAtZeroWithUnit_zero F, isReduction_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨dx, Gx, iGx, rGx, fGx, redx⟩ := (h x).1 hx
    obtain ⟨dy, Gy, iGy, rGy, fGy, redy⟩ := (h y).1 hy
    refine (h _).2 ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le dx dy), Gx + Gy, coeffNormLeOne_add iGx iGy,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add rGx rGy, memIdealRelationsAtZeroWithUnit_add F fGx fGy, isReduction_add redx redy⟩
  | smul c x _ hx =>
    obtain ⟨dx, Gx, iGx, rGx, fGx, redx⟩ := (h x).1 hx
    obtain ⟨c', rfl⟩ := IsLocalRing.residue_surjective c
    refine (h _).2 ⟨(MvPolynomial.totalDegree_smul_le _ _).trans dx, MvPowerSeries.C (c' : E) * Gx,
      fun I => ?_, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) rGx,
      memIdealRelationsAtZeroWithUnit_C_mul F _ fGx, isReduction_C_mul redx c'⟩
    rw [MvPowerSeries.coeff_C_mul, norm_mul]
    have hc : ‖(c' : E)‖ ≤ 1 := (Desingularization.LogResolution.AdditivePolynomials.PivotBasis.mem_normValuationSubring_iff).1 c'.2
    exact mul_le_one₀ hc (norm_nonneg _) (iGx I)

theorem exists_pivotBasis_reducedIdeal (h : F.ReducedIdealEqWithUnit) : ∃ (d : ℕ) (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))
    (β : Fin d → Fin F.m →₀ ℕ), (∀ s, Gb s ∈ F.Ibar) ∧
    (∀ s s', MvPolynomial.coeff (β s') (Gb s) = if s = s' then 1 else 0) ∧
    ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s := by
  have h1 : Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.Ibar ≤ MvPolynomial.restrictTotalDegree (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.dg :=
    Submodule.span_le.2 fun P hP => (MvPolynomial.mem_restrictTotalDegree _ _ _).2 ((h P).1 hP).1
  have : FiniteDimensional (Desingularization.NonarchimedeanAnalysis.NormResidueField E) (Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.Ibar) := Submodule.finiteDimensional_of_le h1
  obtain ⟨d, G, β, hGV, hGp, hGsp⟩ := hasPivotBasis_of_finrank_le _ (Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.Ibar) this le_rfl
  exact ⟨d, G, β, fun s => mem_reducedIdeal_of_mem_span F h (hGV s), hGp, fun Q hQ => hGsp Q (Submodule.subset_span hQ)⟩

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

lemma isRestricted_zero_of_normedField {σ : Type} {H : Type u} [NormedField H] : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ H) := fun δ hδ =>
  Set.finite_empty.subset fun I hI => by
    have : δ ≤ ‖MvPowerSeries.coeff I (0 : MvPowerSeries σ H)‖ := hI
    simp at this; linarith

lemma isRestricted_sum {σ ι : Type} {H : Type u} [NormedField H] [IsUltrametricDist H] (s : Finset ι)
    (f : ι → MvPowerSeries σ H) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero_of_normedField
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma bddAbove_norm_coeff_of_isRestricted {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    BddAbove (Set.range fun I => ‖MvPowerSeries.coeff I f‖) := by
  classical
  refine ⟨max 1 (∑ I ∈ (hf 1 one_pos).toFinset, ‖MvPowerSeries.coeff I f‖), ?_⟩
  rintro _ ⟨I, rfl⟩
  by_cases hI : 1 ≤ ‖MvPowerSeries.coeff I f‖
  · refine le_max_of_le_right (Finset.single_le_sum (f := fun I => ‖MvPowerSeries.coeff I f‖)
      (fun _ _ => norm_nonneg _) ?_)
    simpa using hI
  · exact le_max_of_le_left (le_of_not_ge hI)

lemma isRestricted_monomial {σ : Type} (a : σ →₀ ℕ) (c : E) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.monomial a c) := by
  classical
  intro δ hδ
  refine (Set.finite_singleton a).subset fun I hI => ?_
  have : δ ≤ ‖MvPowerSeries.coeff I (MvPowerSeries.monomial a c)‖ := hI
  rw [MvPowerSeries.coeff_monomial] at this
  by_contra hne
  have hne' : I ≠ a := fun h => hne (by simp [h])
  rw [if_neg hne', norm_zero] at this; linarith

lemma isRestricted_relationsAtZero (i : Fin F.nf) : Desingularization.NonarchimedeanAnalysis.IsRestricted (F.relationsAtZero i) :=
  ResidualIndependence.WeightedTateMembership.isRestricted_restrictYZero_of_memWeightedTate le_rfl (ResidualIndependence.WeightedTateMembership.memWeightedTate_relationSeries F le_rfl le_rfl (by norm_num)
    (by have := F.ρ_lt; linarith) i)

lemma residueNormModXZeroSubOne_nonneg {H : Type u} [NormedField H] (T : E →+* H) (g : MvPowerSeries (Fin F.m) H) :
    0 ≤ F.residueNormModXZeroSubOne T g :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

instance instNonemptySubtypeProdMvPowerSeries {H : Type u} [NormedField H] :
    Nonempty {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2} := ⟨⟨(fun _ => 0, 0), fun _ => isRestricted_zero_of_normedField, isRestricted_zero_of_normedField⟩⟩

lemma isReduction_of_norm_coeff_sub_lt_one {σ : Type} {x y : MvPowerSeries σ E} {G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)} (hx : Desingularization.NonarchimedeanAnalysis.IsReduction x G)
    (hy : ∀ I, ‖MvPowerSeries.coeff I y‖ ≤ 1)
    (hxy : ∀ I, ‖MvPowerSeries.coeff I y - MvPowerSeries.coeff I x‖ < 1) : Desingularization.NonarchimedeanAnalysis.IsReduction y G := by
  intro I
  obtain ⟨a, ha, hb⟩ := hx I
  refine ⟨⟨MvPowerSeries.coeff I y, mem_normValuationSubring_iff.2 (hy I)⟩, rfl, ?_⟩
  rw [← hb, ← sub_eq_zero, ← map_sub]
  refine (residue_eq_zero_iff_norm_lt_one _).2 ?_
  show ‖MvPowerSeries.coeff I y - (a : E)‖ < 1
  rw [ha]; exact hxy I

theorem norm_le_residueNormModXZeroSubOne_of_not_pivot (h : F.ReducedIdealEqWithUnit) {d : ℕ} (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E))
    (β : Fin d → Fin F.m →₀ ℕ) (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s)
    {s : ℕ} (a : Fin s → Fin F.m →₀ ℕ) (ha : Function.Injective a) (hnp : ∀ r t, a r ≠ β t)
    (hdeg : ∀ r, ((a r).sum fun _ e => e) ≤ F.dg) (b : Fin s → E) (r : Fin s) :
    ‖b r‖ ≤ F.residueNormModXZeroSubOne (RingHom.id E)
      (∑ r', MvPowerSeries.C (b r') * MvPowerSeries.monomial (a r') (1 : E)) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨r1, -, hr1⟩ := Finset.exists_max_image Finset.univ (fun r => ‖b r‖) ⟨r, Finset.mem_univ _⟩
  set Qs : MvPowerSeries (Fin F.m) E :=
    ∑ r', MvPowerSeries.C (b r') * MvPowerSeries.monomial (a r') (1 : E) with hQs
  have hbr1 : F.residueNormModXZeroSubOne (RingHom.id E) Qs < ‖b r1‖ := lt_of_lt_of_le hlt (hr1 r (Finset.mem_univ _))
  have hb1pos : 0 < ‖b r1‖ := lt_of_le_of_lt (residueNormModXZeroSubOne_nonneg F _ _) hbr1
  have hb1 : b r1 ≠ 0 := norm_pos_iff.1 hb1pos
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at hbr1
  have := instNonemptySubtypeProdMvPowerSeries F (H := E)
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt hbr1
  have hmapid : ∀ f : MvPowerSeries (Fin F.m) E, MvPowerSeries.map (RingHom.id E) f = f := fun f => by
    ext J; simp
  simp only [hmapid] at hq
  set I0 : MvPowerSeries (Fin F.m) E := ∑ i, q.1.1 i * F.relationsAtZero i + q.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)
    with hI0
  have hI0r : Desingularization.NonarchimedeanAnalysis.IsRestricted I0 :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (isRestricted_sum _ _ fun i _ =>
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (q.2.1 i) (isRestricted_relationsAtZero F i))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul q.2.2 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub
        (isRestricted_monomial _ _) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C 1)))
  have hQsr : Desingularization.NonarchimedeanAnalysis.IsRestricted Qs := isRestricted_sum _ _ fun r' _ =>
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_monomial _ _)
  set A := Qs + I0 with hA
  have hAeq : Qs + ∑ i, q.1.1 i * F.relationsAtZero i + q.1.2 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) = A := by
    rw [hA, hI0, add_assoc]
  rw [hAeq] at hq
  have hAr : Desingularization.NonarchimedeanAnalysis.IsRestricted A := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add hQsr hI0r
  have hAJ : ∀ J, ‖MvPowerSeries.coeff J A‖ < ‖b r1‖ := fun J =>
    lt_of_le_of_lt (le_ciSup (bddAbove_norm_coeff_of_isRestricted hAr) J) hq
  set u := (b r1)⁻¹ with hu
  have hunorm : ‖u‖ * ‖b r1‖ = 1 := by rw [hu, norm_inv, inv_mul_cancel₀ hb1pos.ne']
  have hub : ∀ r', ‖u * b r'‖ ≤ 1 := fun r' => by
    rw [norm_mul, ← hunorm]
    exact mul_le_mul_of_nonneg_left (hr1 r' (Finset.mem_univ _)) (norm_nonneg _)
  let w : Fin s → normValuationSubring E := fun r' => ⟨u * b r', mem_normValuationSubring_iff.2 (hub r')⟩
  set Gb' : MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E) :=
    ∑ r', MvPolynomial.monomial (a r') (IsLocalRing.residue (normValuationSubring E) (w r')) with hGb'
  set G : MvPowerSeries (Fin F.m) E := -(MvPowerSeries.C u * I0) with hG
  have hQsJ : ∀ J, MvPowerSeries.coeff J Qs = ∑ r', if a r' = J then b r' else 0 := fun J => by
    rw [hQs, map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    by_cases hJ : J = a r'
    · rw [if_pos hJ, if_pos hJ.symm, mul_one]
    · rw [if_neg hJ, if_neg (Ne.symm hJ), mul_zero]
  let wJ : (Fin F.m →₀ ℕ) → normValuationSubring E := fun J => ∑ r', if a r' = J then w r' else 0
  have hwJ : ∀ J, ((wJ J : normValuationSubring E) : E) = u * MvPowerSeries.coeff J Qs := fun J => by
    rw [hQsJ, Finset.mul_sum]
    show (normValuationSubring E).subtype (wJ J) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    split_ifs <;> simp [w]
  have hGe : G = MvPowerSeries.C u * Qs - MvPowerSeries.C u * A := by rw [hG, hA]; ring
  have hGJ : ∀ J, MvPowerSeries.coeff J G = ((wJ J : normValuationSubring E) : E) - u * MvPowerSeries.coeff J A := fun J => by
    rw [hGe, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, hwJ]
  have hsmall : ∀ J, ‖u * MvPowerSeries.coeff J A‖ < 1 := fun J => by
    rw [norm_mul, ← hunorm]
    exact mul_lt_mul_of_pos_left (hAJ J) (norm_pos_iff.2 (inv_ne_zero hb1))
  have hGint : CoeffNormLeOne G := fun J => by
    rw [hGJ, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (mem_normValuationSubring_iff.1 (wJ J).2) (by rw [norm_neg]; exact (hsmall J).le))
  have hGred : Desingularization.NonarchimedeanAnalysis.IsReduction G Gb' := by
    intro J
    refine ⟨⟨MvPowerSeries.coeff J G, mem_normValuationSubring_iff.2 (hGint J)⟩, rfl, ?_⟩
    have h1 : IsLocalRing.residue (normValuationSubring E) ⟨MvPowerSeries.coeff J G, mem_normValuationSubring_iff.2 (hGint J)⟩ =
        IsLocalRing.residue (normValuationSubring E) (wJ J) := by
      rw [← sub_eq_zero, ← map_sub]
      refine (residue_eq_zero_iff_norm_lt_one _).2 ?_
      show ‖MvPowerSeries.coeff J G - ((wJ J : normValuationSubring E) : E)‖ < 1
      rw [hGJ, sub_sub_cancel_left, norm_neg]; exact hsmall J
    rw [h1, hGb', MvPolynomial.coeff_sum, map_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  have hGr : Desingularization.NonarchimedeanAnalysis.IsRestricted G := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg
    (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C u) hI0r)
  have hMemRelations : F.MemIdealRelationsAtZeroWithUnit G := by
    refine ⟨fun i => -(MvPowerSeries.C u * q.1.1 i), -(MvPowerSeries.C u * q.1.2),
      fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C u) (q.2.1 i)),
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_neg (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C u) q.2.2), ?_⟩
    rw [hG, hI0, mul_add, Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have hGbdeg : Gb'.totalDegree ≤ F.dg := by
    rw [hGb']
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun r' _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hdeg r')
  have hmem : Gb' ∈ F.Ibar := (h Gb').2 ⟨hGbdeg, G, hGint, hGr, hMemRelations, hGred⟩
  have hzero : Gb' = 0 := by
    rw [hsp Gb' hmem]
    refine Finset.sum_eq_zero fun t _ => ?_
    have : MvPolynomial.coeff (β t) Gb' = 0 := by
      rw [hGb', MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun r' _ => ?_
      rw [MvPolynomial.coeff_monomial, if_neg (hnp r' t)]
    rw [this, zero_smul]
  have hone : MvPolynomial.coeff (a r1) Gb' = 1 := by
    rw [hGb', MvPolynomial.coeff_sum, Finset.sum_eq_single r1]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      have : w r1 = 1 := Subtype.ext (by simp [w, hu, inv_mul_cancel₀ hb1])
      rw [this, map_one]
    · intro r' _ hr'
      rw [MvPolynomial.coeff_monomial, if_neg (fun h => hr' (ha h))]
    · intro h; exact absurd (Finset.mem_univ r1) h
  rw [hzero, MvPolynomial.coeff_zero_apply] at hone
  exact zero_ne_one hone

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem exists_pivot_normalized_lift {m d dg : ℕ} (Gb : Fin d → MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin m →₀ ℕ)
    (hp : ∀ s s', MvPolynomial.coeff (β s') (Gb s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (Gb s).totalDegree ≤ dg)
    (G0 : Fin d → MvPolynomial (Fin m) E) (hG0deg : ∀ s, (G0 s).totalDegree ≤ dg)
    (hG0int : ∀ s I, ‖MvPolynomial.coeff I (G0 s)‖ ≤ 1)
    (hRed : ∀ s, Desingularization.NonarchimedeanAnalysis.IsReduction (G0 s : MvPowerSeries (Fin m) E) (Gb s)) :
    ∃ (G0' : Fin d → MvPolynomial (Fin m) E) (c : ℝ), 0 ≤ c ∧ c < 1 ∧
      (∀ s, (G0' s).totalDegree ≤ dg) ∧ (∀ s I, ‖MvPolynomial.coeff I (G0' s)‖ ≤ 1) ∧
      (∀ s, Desingularization.NonarchimedeanAnalysis.IsReduction (G0' s : MvPowerSeries (Fin m) E) (Gb s)) ∧
      (∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0) ∧
      (∀ s I, ‖MvPolynomial.coeff I (G0 s - G0' s)‖ ≤ c) ∧
      (∀ s I, MvPolynomial.coeff I (G0 s - G0' s) ≠ 0 → (I.sum fun _ e => e) ≤ dg) := by
  classical
  have hinj : Function.Injective β := by
    intro s₁ s₂ h12
    have h1 := hp s₁ s₂
    rw [← h12, hp s₁ s₁, if_pos rfl] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1
  set e : Fin d → Fin d → E := fun s s' =>
    MvPolynomial.coeff (β s') (G0 s) - if s = s' then 1 else 0 with he
  have he1 : ∀ s s', ‖e s s'‖ < 1 := by
    intro s s'
    obtain ⟨a, ha, hb⟩ := hRed s (β s')
    rw [MvPolynomial.coeff_coe] at ha
    let w : normValuationSubring E := if s = s' then 1 else 0
    have hw : ((w : normValuationSubring E) : E) = if s = s' then 1 else 0 := by
      simp only [w]; split_ifs <;> rfl
    have hres : IsLocalRing.residue (normValuationSubring E) (a - w) = 0 := by
      rw [map_sub, hb, hp]
      simp only [w]; split_ifs <;> simp
    have := (residue_eq_zero_iff_norm_lt_one _).1 hres
    rw [he]
    simpa [ha, hw] using this
  set c : ℝ := ((Finset.univ.sup fun x : Fin d × Fin d => ‖e x.1 x.2‖₊ : ℝ≥0) : ℝ) with hc
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  have hc1 : c < 1 := by
    rw [hc, ← NNReal.coe_one, NNReal.coe_lt_coe]
    refine (Finset.sup_lt_iff (by norm_num)).2 fun x _ => ?_
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact he1 x.1 x.2
  have hec : ∀ s s', ‖e s s'‖ ≤ c := fun s s' => by
    rw [hc, ← coe_nnnorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun x : Fin d × Fin d => ‖e x.1 x.2‖₊) (Finset.mem_univ (s, s'))
  set corr : Fin d → MvPolynomial (Fin m) E := fun s => ∑ s', MvPolynomial.monomial (β s') (e s s')
    with hcorr
  have hcc : ∀ s I, MvPolynomial.coeff I (corr s) = ∑ s', if β s' = I then e s s' else 0 := by
    intro s I; rw [hcorr, MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun s' _ => MvPolynomial.coeff_monomial _ _ _
  have hcorr_le : ∀ s I, ‖MvPolynomial.coeff I (corr s)‖ ≤ c := fun s I => by
    rw [hcc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0 fun s' _ => ?_
    split_ifs
    · exact hec s s'
    · simpa using hc0
  have hβdeg : ∀ s', ((β s').sum fun _ e => e) ≤ dg := fun s' => by
    refine le_trans (MvPolynomial.le_totalDegree ?_) (hdeg s')
    rw [MvPolynomial.mem_support_iff, hp, if_pos rfl]; exact one_ne_zero
  refine ⟨fun s => G0 s - corr s, c, hc0, hc1, fun s => ?_, fun s I => ?_, fun s => ?_, fun s s' => ?_,
    fun s I => ?_, fun s I hI => ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (hG0deg s) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s' _ => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hβdeg s')
  · rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hG0int s I) (by rw [norm_neg]; exact (hcorr_le s I).trans hc1.le))
  · refine isReduction_of_norm_coeff_sub_lt_one (hRed s) (fun I => ?_) (fun I => ?_)
    · rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sub, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hG0int s I) (by rw [norm_neg]; exact (hcorr_le s I).trans hc1.le))
    · rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, MvPolynomial.coeff_sub, sub_sub_cancel_left,
        norm_neg]
      exact lt_of_le_of_lt (hcorr_le s I) hc1
  · show MvPolynomial.coeff (β s') (G0 s - corr s) = _
    rw [MvPolynomial.coeff_sub, hcc, Finset.sum_eq_single s']
    · rw [if_pos rfl, he]; ring
    · intro s'' _ hs''; rw [if_neg (fun h => hs'' (hinj h))]
    · intro h; exact absurd (Finset.mem_univ s') h
  · show ‖MvPolynomial.coeff I (G0 s - (G0 s - corr s))‖ ≤ c
    rw [sub_sub_cancel]; exact hcorr_le s I
  · have hI' : MvPolynomial.coeff I (corr s) ≠ 0 := by
      have : G0 s - (G0 s - corr s) = corr s := sub_sub_cancel _ _
      rwa [this] at hI
    rw [hcc] at hI'
    obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI'
    have : β s' = I := by by_contra hne; exact hs' (if_neg hne)
    rw [← this]; exact hβdeg s'

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma coeff_evalSubst {σ τ : Type} (G : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H) (J : τ →₀ ℕ) :
    MvPowerSeries.coeff J (evalSubst G z) =
      ∑' I : σ →₀ ℕ, MvPowerSeries.coeff I G * MvPowerSeries.coeff J (I.prod fun i k => z i ^ k) := rfl

lemma evalSubst_restrictYZero {m M1 : ℕ} (G : MvPowerSeries (Fin m ⊕ Fin M1) H) (zX : Fin m → MvPowerSeries (Fin m) H) :
    evalSubst G (Sum.elim zX fun _ => 0) = evalSubst (restrictYZero G) zX := by
  classical
  ext J
  rw [coeff_evalSubst, coeff_evalSubst]
  set f : (Fin m ⊕ Fin M1 →₀ ℕ) → H := fun I => MvPowerSeries.coeff I G *
    MvPowerSeries.coeff J (I.prod fun i k => Sum.elim zX (fun _ => (0 : MvPowerSeries (Fin m) H)) i ^ k)
    with hf
  have hsupp : Function.support f ⊆ Set.range (ResidualIndependence.WeightedTateMembership.inlMultiIndex (m := m) (M1 := M1)) := by
    intro I hI
    have hY : ∀ r, I (Sum.inr r) = 0 := by
      intro r
      by_contra hr
      apply hI
      show MvPowerSeries.coeff I G * MvPowerSeries.coeff J (I.prod fun i k => Sum.elim zX _ i ^ k) = 0
      have : (I.prod fun i k => Sum.elim zX (fun _ => (0 : MvPowerSeries (Fin m) H)) i ^ k) = 0 :=
        Finset.prod_eq_zero (i := Sum.inr r) (Finsupp.mem_support_iff.2 hr) (by simp [zero_pow hr])
      rw [this, map_zero, mul_zero]
    exact ⟨ResidualIndependence.WeightedTateMembership.restrictX I, ResidualIndependence.WeightedTateMembership.inlMultiIndex_restrictX_of_inr_eq_zero I hY⟩
  rw [← Function.Injective.tsum_eq ResidualIndependence.WeightedTateMembership.inlMultiIndex_injective hsupp]
  refine tsum_congr fun J' => ?_
  rw [hf]
  simp only
  rw [ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]
  congr 2
  unfold ResidualIndependence.WeightedTateMembership.inlMultiIndex
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma evalSubst_coe_eq_aeval {σ τ : Type} (P : MvPolynomial σ H) (z : σ → MvPolynomial τ H) :
    evalSubst (P : MvPowerSeries σ H) (fun i => (z i : MvPowerSeries τ H)) =
      ((MvPolynomial.aeval z P : MvPolynomial τ H) : MvPowerSeries τ H) := by
  classical
  ext J
  rw [coeff_evalSubst, tsum_eq_sum (s := P.support)]
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    have hc : ∀ Q : MvPolynomial τ H, (Q : MvPowerSeries τ H) = MvPolynomial.coeToMvPowerSeries.ringHom Q :=
      fun Q => rfl
    rw [hc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod, MvPolynomial.algebraMap_eq]
    rw [show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C (MvPolynomial.coeff I P)) =
      MvPowerSeries.C (MvPolynomial.coeff I P) from MvPolynomial.coe_C _, MvPowerSeries.coeff_C_mul,
      MvPolynomial.coeff_coe]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]; rfl
  · intro I hI
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul]

lemma norm_coeff_pow_le {τ : Type} (f : MvPowerSeries τ H) {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ J, ‖MvPowerSeries.coeff J f‖ ≤ r) (k : ℕ) (J : τ →₀ ℕ) :
    ‖MvPowerSeries.coeff J (f ^ k)‖ ≤ r ^ k := by
  classical
  induction k generalizing J with
  | zero =>
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ResidualIndependence.WeightedTateMembership.norm_coeff_mul_le _ _ (pow_nonneg (by linarith) _) (by linarith) ih hf J

lemma norm_coeff_finsuppProd_pow_le {σ τ : Type} (z : σ → MvPowerSeries τ H) {r : ℝ} (hr : 1 ≤ r)
    (hz : ∀ i J, ‖MvPowerSeries.coeff J (z i)‖ ≤ r) (I : σ →₀ ℕ) (J : τ →₀ ℕ) :
    ‖MvPowerSeries.coeff J (I.prod fun i k => z i ^ k)‖ ≤ r ^ (I.sum fun _ e => e) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  generalize I.support = s
  induction s using Finset.induction_on generalizing J with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact ResidualIndependence.WeightedTateMembership.norm_coeff_mul_le _ _ (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      (norm_coeff_pow_le _ hr (hz a) _) ih J

lemma norm_coeff_evalSubst_le {σ τ : Type} (g : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H) {r K : ℝ} (hr : 1 ≤ r)
    (hK : 0 ≤ K) (hz : ∀ i J, ‖MvPowerSeries.coeff J (z i)‖ ≤ r)
    (hg : ∀ I, ‖MvPowerSeries.coeff I g‖ * r ^ (I.sum fun _ e => e) ≤ K) (J : τ →₀ ℕ) :
    ‖MvPowerSeries.coeff J (evalSubst g z)‖ ≤ K := by
  rw [coeff_evalSubst]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hK fun I => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_coeff_finsuppProd_pow_le z hr hz I J) (norm_nonneg _)).trans (hg I)

variable [CompleteSpace H]

lemma summable_evalSubst_coeff_terms {σ τ : Type} (g : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H) {r : ℝ}
    (hr : 1 ≤ r) (hz : ∀ i J, ‖MvPowerSeries.coeff J (z i)‖ ≤ r)
    (hg : ∀ δ : ℝ, 0 < δ → {I | δ ≤ ‖MvPowerSeries.coeff I g‖ * r ^ (I.sum fun _ e => e)}.Finite)
    (J : τ →₀ ℕ) :
    Summable fun I : σ →₀ ℕ => MvPowerSeries.coeff I g * MvPowerSeries.coeff J (I.prod fun i k => z i ^ k) := by
  refine ResidualIndependence.WeightedTateMembership.summable_of_setOf_le_norm_finite fun δ hδ => (hg δ hδ).subset fun I hI => ?_
  have hI' : δ ≤ ‖MvPowerSeries.coeff I g * MvPowerSeries.coeff J (I.prod fun i k => z i ^ k)‖ := hI
  show δ ≤ ‖MvPowerSeries.coeff I g‖ * r ^ (I.sum fun _ e => e)
  rw [norm_mul] at hI'
  exact hI'.trans (mul_le_mul_of_nonneg_left (norm_coeff_finsuppProd_pow_le z hr hz I J) (norm_nonneg _))

lemma evalSubst_sub {σ τ : Type} (f g : MvPowerSeries σ H) (z : σ → MvPowerSeries τ H)
    (hf : ∀ J, Summable fun I : σ →₀ ℕ => MvPowerSeries.coeff I f * MvPowerSeries.coeff J (I.prod fun i k => z i ^ k))
    (hg : ∀ J, Summable fun I : σ →₀ ℕ => MvPowerSeries.coeff I g * MvPowerSeries.coeff J (I.prod fun i k => z i ^ k)) :
    evalSubst (f - g) z = evalSubst f z - evalSubst g z := by
  ext J
  rw [map_sub, coeff_evalSubst, coeff_evalSubst, coeff_evalSubst, ← (hf J).tsum_sub (hg J)]
  refine tsum_congr fun I => ?_
  rw [map_sub, sub_mul]

end

section
variable {H : Type u} [Field H] {m : ℕ}

noncomputable def dehomogVar (l : Fin m) : MvPolynomial (Fin m) H :=
  if (l : ℕ) = 0 then 1 else MvPolynomial.X l

noncomputable def dehomogenize : MvPolynomial (Fin m) H →ₐ[H] MvPolynomial (Fin m) H := MvPolynomial.aeval dehomogVar

lemma dehomogenize_linearSubst (N : Matrix (Fin m) (Fin m) H) (P : MvPolynomial (Fin m) H) :
    dehomogenize (linearSubst N P) = MvPolynomial.aeval (fun a => ∑ l, MvPolynomial.C (N a l) * dehomogVar l) P := by
  have : (dehomogenize (H := H) (m := m)).comp (linearSubst N) =
      MvPolynomial.aeval (fun a => ∑ l, MvPolynomial.C (N a l) * dehomogVar l) := by
    apply MvPolynomial.algHom_ext; intro a
    rw [AlgHom.comp_apply, linearSubst_X, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, dehomogenize, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  rw [← this]; rfl

lemma exists_sub_dehomogenize_eq_mul_X_zero_sub_one (hm : 0 < m) (P : MvPolynomial (Fin m) H) :
    ∃ Q : MvPolynomial (Fin m) H, P - dehomogenize P = Q * (MvPolynomial.X ⟨0, hm⟩ - 1) := by
  set I : Ideal (MvPolynomial (Fin m) H) := Ideal.span {MvPolynomial.X ⟨0, hm⟩ - 1}
  have hcomp : (Ideal.Quotient.mkₐ H I).comp dehomogenize = Ideal.Quotient.mkₐ H I := by
    apply MvPolynomial.algHom_ext; intro l
    rw [AlgHom.comp_apply, dehomogenize, MvPolynomial.aeval_X, dehomogVar]
    split_ifs with hl
    · have hl' : l = ⟨0, hm⟩ := Fin.ext hl
      subst hl'
      simp only [map_one, Ideal.Quotient.mkₐ_eq_mk]
      rw [← map_one (Ideal.Quotient.mk I)]
      exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)).symm
    · rfl
  have h1 : Ideal.Quotient.mkₐ H I (dehomogenize P) = Ideal.Quotient.mkₐ H I P := by
    rw [← AlgHom.comp_apply, hcomp]
  have h2 : P - dehomogenize P ∈ I := by
    rw [← Ideal.Quotient.eq]
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using h1.symm
  exact (Ideal.mem_span_singleton'.1 h2).imp fun Q hQ => hQ.symm

end

lemma coe_dehomogVar {H : Type u} [NormedField H] {m : ℕ} (l : Fin m) :
    ((dehomogVar l : MvPolynomial (Fin m) H) : MvPowerSeries (Fin m) H) = frameCoord l := by
  unfold dehomogVar frameCoord; split_ifs <;> simp
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

lemma degree_eq_sum {m : ℕ} (I : Fin m →₀ ℕ) : I.degree = I.sum fun _ e => e := rfl

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

def IsRestrictedRadius (R : ℝ) (g : MvPowerSeries (Fin m) E) : Prop :=
  ∀ δ : ℝ, 0 < δ → {I : Fin m →₀ ℕ | δ ≤ ‖g I‖ * R ^ I.degree}.Finite

lemma exists_bound_of_isRestrictedRadius {R : ℝ} {g : MvPowerSeries (Fin m) E} (hg : IsRestrictedRadius R g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ I, ‖MvPowerSeries.coeff I g‖ * R ^ I.degree ≤ K := by
  classical
  refine ⟨max 1 (∑ I ∈ (hg 1 one_pos).toFinset, ‖g I‖ * R ^ I.degree), le_max_of_le_left zero_le_one,
    fun I => ?_⟩
  show ‖g I‖ * R ^ I.degree ≤ _
  by_cases hI : 1 ≤ ‖g I‖ * R ^ I.degree
  · refine le_max_of_le_right ?_
    have hmem : I ∈ (hg 1 one_pos).toFinset := by simpa using hI
    refine Finset.single_le_sum (f := fun I => ‖g I‖ * R ^ I.degree) (fun J hJ => ?_) hmem
    have : 1 ≤ ‖g J‖ * R ^ J.degree := by simpa using hJ
    linarith
  · exact le_max_of_le_left (le_of_not_ge hI)

lemma isRestricted_of_isRestrictedRadius {R : ℝ} (hR : 1 ≤ R) {g : MvPowerSeries (Fin m) E} (hg : IsRestrictedRadius R g) : Desingularization.NonarchimedeanAnalysis.IsRestricted g :=
  fun δ hδ => (hg δ hδ).subset fun I hI => by
    have : δ ≤ ‖MvPowerSeries.coeff I g‖ := hI
    show δ ≤ ‖g I‖ * R ^ I.degree
    exact this.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

lemma isRestrictedRadius_of_le {R R' : ℝ} (h0 : 0 ≤ R') (hRR : R' ≤ R) {g : MvPowerSeries (Fin m) E}
    (hg : IsRestrictedRadius R g) : IsRestrictedRadius R' g :=
  fun δ hδ => (hg δ hδ).subset fun I hI => by
    have : δ ≤ ‖g I‖ * R' ^ I.degree := hI
    show δ ≤ ‖g I‖ * R ^ I.degree
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hRR _) (norm_nonneg _))

variable {M1 : ℕ}

lemma degreeX_inlMultiIndex (J : Fin m →₀ ℕ) : ResidualIndependence.WeightedTateMembership.degreeX (ResidualIndependence.WeightedTateMembership.inlMultiIndex (M1 := M1) J) = J.degree := by
  unfold ResidualIndependence.WeightedTateMembership.degreeX ResidualIndependence.WeightedTateMembership.inlMultiIndex
  rw [Finsupp.sum_mapDomain_index (fun i => by cases i <;> rfl) (fun i _ _ => by cases i <;> rfl)]
  rfl

lemma radiusEpsWeight_inlMultiIndex (R ε : ℝ) (J : Fin m →₀ ℕ) :
    ResidualIndependence.WeightedTateMembership.radiusEpsWeight R ε (ResidualIndependence.WeightedTateMembership.inlMultiIndex (M1 := M1) J) = R ^ J.degree := by
  unfold ResidualIndependence.WeightedTateMembership.radiusEpsWeight; rw [degreeX_inlMultiIndex, ResidualIndependence.WeightedTateMembership.degreeY_inlMultiIndex, pow_zero, mul_one]

lemma memWeightedTate_ofXSeries {R ε : ℝ} {q : MvPowerSeries (Fin m) E} (hq : IsRestrictedRadius R q) :
    ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε (ResidualIndependence.WeightedTateMembership.ofXSeries (M1 := M1) q) := by
  classical
  intro δ hδ
  refine ((hq δ hδ).image ResidualIndependence.WeightedTateMembership.inlMultiIndex).subset fun I hI => ?_
  have hI' : δ ≤ ‖MvPowerSeries.coeff I (ResidualIndependence.WeightedTateMembership.ofXSeries (M1 := M1) q)‖ * ResidualIndependence.WeightedTateMembership.radiusEpsWeight R ε I := hI
  have hc : MvPowerSeries.coeff I (ResidualIndependence.WeightedTateMembership.ofXSeries (M1 := M1) q) =
      if ∀ r, I (Sum.inr r) = 0 then MvPowerSeries.coeff (ResidualIndependence.WeightedTateMembership.restrictX I) q else 0 := rfl
  by_cases hY : ∀ r, I (Sum.inr r) = 0
  · rw [hc, if_pos hY, ← ResidualIndependence.WeightedTateMembership.inlMultiIndex_restrictX_of_inr_eq_zero I hY, radiusEpsWeight_inlMultiIndex, ResidualIndependence.WeightedTateMembership.inlMultiIndex_restrictX_of_inr_eq_zero I hY] at hI'
    exact ⟨ResidualIndependence.WeightedTateMembership.restrictX I, hI', ResidualIndependence.WeightedTateMembership.inlMultiIndex_restrictX_of_inr_eq_zero I hY⟩
  · rw [hc, if_neg hY, norm_zero, zero_mul] at hI'; linarith

lemma isRestrictedRadius_restrictYZero {R ε : ℝ} {f : MvPowerSeries (Fin m ⊕ Fin M1) E} (hf : ResidualIndependence.WeightedTateMembership.MemWeightedTate R ε f) :
    IsRestrictedRadius R (restrictYZero f) := by
  intro δ hδ
  refine ((hf δ hδ).preimage ResidualIndependence.WeightedTateMembership.inlMultiIndex_injective.injOn).subset fun J hJ => ?_
  have hJ' : δ ≤ ‖restrictYZero f J‖ * R ^ J.degree := hJ
  show δ ≤ ‖MvPowerSeries.coeff (ResidualIndependence.WeightedTateMembership.inlMultiIndex J) f‖ * ResidualIndependence.WeightedTateMembership.radiusEpsWeight R ε (ResidualIndependence.WeightedTateMembership.inlMultiIndex J)
  rw [radiusEpsWeight_inlMultiIndex]; exact hJ'

end

section
variable {H : Type u} [Field H] {m : ℕ}

lemma totalDegree_linearForm_le_one (N : Matrix (Fin m) (Fin m) H) (a : Fin m) :
    (∑ l, MvPolynomial.C (N a l) * MvPolynomial.X l : MvPolynomial (Fin m) H).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_X _).le

lemma totalDegree_linearSubst_le (N : Matrix (Fin m) (Fin m) H) (P : MvPolynomial (Fin m) H) :
    (linearSubst N P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [linearSubst, MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  unfold Finsupp.prod Finsupp.sum
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (totalDegree_linearForm_le_one N a)).trans (by rw [mul_one])

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ) {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma supNorm_le {g : MvPowerSeries (Fin F.m) H} {s : ℝ} (h : ∀ J, ‖MvPowerSeries.coeff J g‖ ≤ s) :
    Desingularization.NonarchimedeanAnalysis.supNorm g ≤ s := ciSup_le h

lemma residueNormModXZeroSubOne_le (T : E →+* H) (g : MvPowerSeries (Fin F.m) H) (q : Fin F.nf → MvPowerSeries (Fin F.m) H)
    (q0 : MvPowerSeries (Fin F.m) H) (hq : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) (hq0 : Desingularization.NonarchimedeanAnalysis.IsRestricted q0) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ J, ‖MvPowerSeries.coeff J (g + ∑ i, q i * MvPowerSeries.map T (F.relationsAtZero i) +
      q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1))‖ ≤ s) : F.residueNormModXZeroSubOne T g ≤ s :=
  (ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact Real.iSup_nonneg fun _ => norm_nonneg _⟩
    (⟨(q, q0), hq, hq0⟩ : {q : (Fin F.nf → MvPowerSeries (Fin F.m) H) × MvPowerSeries (Fin F.m) H //
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q.1 i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q.2})).trans (supNorm_le F h)

lemma exists_supNorm_lt_of_residueNormModXZeroSubOne_eq_zero (T : E →+* H) {g : MvPowerSeries (Fin F.m) H} (hg : F.residueNormModXZeroSubOne T g = 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (q : Fin F.nf → MvPowerSeries (Fin F.m) H) (q0 : MvPowerSeries (Fin F.m) H),
      (∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted q0 ∧ Desingularization.NonarchimedeanAnalysis.supNorm (g + ∑ i, q i * MvPowerSeries.map T (F.relationsAtZero i) +
        q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) < δ := by
  have := instNonemptySubtypeProdMvPowerSeries F (H := H)
  have h1 : F.residueNormModXZeroSubOne T g < δ := hg ▸ hδ
  unfold FrobeniusFiniteFrame.residueNormModXZeroSubOne at h1
  obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt h1
  exact ⟨q.1.1, q.1.2, q.2.1, q.2.2, hq⟩

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

theorem exists_memRelationIdealWithUnit_restrictYZero_eq {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1) (q : Fin F.nf → MvPowerSeries (Fin F.m) E)
    (q0 : MvPowerSeries (Fin F.m) E) (hq : ∀ i, IsRestrictedRadius R (q i)) (hq0 : IsRestrictedRadius R q0) :
    ∃ Gt : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E, F.MemRelationIdealWithUnit R (1/2) Gt ∧
      restrictYZero Gt = ∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) ∧
      IsRestrictedRadius R (∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)) := by
  have hR0 : (0:ℝ) ≤ R := by linarith
  have hε : (0:ℝ) ≤ 1/2 := by norm_num
  set Gt : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E :=
    ∑ i, ResidualIndependence.WeightedTateMembership.ofXSeries (q i) * F.relationSeries i +
      ResidualIndependence.WeightedTateMembership.ofXSeries q0 * (MvPowerSeries.X (Sum.inl ⟨0, F.m_pos⟩) - 1) with hGt
  have hk : restrictYZero Gt = ∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) := by
    rw [hGt, ResidualIndependence.WeightedTateMembership.restrictYZero_add, ResidualIndependence.WeightedTateMembership.restrictYZero_sum, ResidualIndependence.WeightedTateMembership.restrictYZero_mul, ResidualIndependence.WeightedTateMembership.restrictYZero_sub,
      ResidualIndependence.WeightedTateMembership.restrictYZero_X_inl, ResidualIndependence.WeightedTateMembership.restrictYZero_one, ResidualIndependence.WeightedTateMembership.restrictYZero_ofXSeries]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ResidualIndependence.WeightedTateMembership.restrictYZero_mul, ResidualIndependence.WeightedTateMembership.restrictYZero_ofXSeries]; rfl
  have hW : ResidualIndependence.WeightedTateMembership.MemWeightedTate R (1/2) Gt :=
    (ResidualIndependence.WeightedTateMembership.MemWeightedTate.sum hR0 hε _ _ fun i _ =>
      (memWeightedTate_ofXSeries (hq i)).mul hR0 hε (ResidualIndependence.WeightedTateMembership.memWeightedTate_relationSeries F hR1 hε (by norm_num) hρ i)).add hR0 hε
      ((memWeightedTate_ofXSeries hq0).mul hR0 hε ((ResidualIndependence.WeightedTateMembership.MemWeightedTate.of_X _).sub hR0 hε ResidualIndependence.WeightedTateMembership.MemWeightedTate.one))
  refine ⟨Gt, ⟨fun i => ResidualIndependence.WeightedTateMembership.ofXSeries (q i), fun _ => 0, ResidualIndependence.WeightedTateMembership.ofXSeries q0,
    fun i => (ResidualIndependence.WeightedTateMembership.isWeightedRestricted_iff_memWeightedTate _ _ _).2 (memWeightedTate_ofXSeries (hq i)),
    fun _ => (ResidualIndependence.WeightedTateMembership.isWeightedRestricted_iff_memWeightedTate _ _ _).2 ResidualIndependence.WeightedTateMembership.MemWeightedTate.zero,
    (ResidualIndependence.WeightedTateMembership.isWeightedRestricted_iff_memWeightedTate _ _ _).2 (memWeightedTate_ofXSeries hq0), by simp [hGt]⟩, hk, ?_⟩
  rw [← hk]; exact isRestrictedRadius_restrictYZero hW

noncomputable def matrixLinearForms {H : Type u} [NormedField H] {m : ℕ} (N : Matrix (Fin m) (Fin m) H) :
    Fin m → MvPowerSeries (Fin m) H := fun l => ∑ l', MvPowerSeries.C (N l l') * frameCoord l'

lemma norm_coeff_matrixLinearForms_le {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} (N : Matrix (Fin m) (Fin m) H)
    {r : ℝ} (hr : 0 ≤ r) (hN : ∀ l l', ‖N l l'‖ ≤ r) (l : Fin m) (J : Fin m →₀ ℕ) :
    ‖MvPowerSeries.coeff J (matrixLinearForms N l)‖ ≤ r := by
  classical
  unfold matrixLinearForms
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun l' _ => ?_
  rw [MvPowerSeries.coeff_C_mul, norm_mul]
  have : ‖MvPowerSeries.coeff J (frameCoord (H := H) l')‖ ≤ 1 := by
    unfold frameCoord; split_ifs
    · rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
    · rw [MvPowerSeries.coeff_X]; split_ifs <;> simp
  exact (mul_le_mul (hN l l') this (norm_nonneg _) hr).trans (by rw [mul_one])

theorem residueNormModXZeroSubOne_evalSubst_eq_zero [CharP E p] (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : MvPowerSeries (Fin F.m) E)
    (hq : ∀ i, IsRestrictedRadius R (q i)) (hq0 : IsRestrictedRadius R q0)
    (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : E →+* H)
    (hT : ∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) (ha : ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) (hL : F.AreLinkedOnGround T₁ T₂)
    (hN : ∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ R) :
    F.residueNormModXZeroSubOne T₂ (evalSubst (MvPowerSeries.map T₁
      (∑ i, q i * F.relationsAtZero i + q0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)))
      (matrixLinearForms ((F.M.map T₁) * (F.M.map T₂)⁻¹))) = 0 := by
  obtain ⟨Gt, hAA, hk, -⟩ := exists_memRelationIdealWithUnit_restrictYZero_eq F hR1 hρ q q0 hq hq0
  have hzY : ∀ (r : Fin F.M1) (l' : Fin F.m),
      ‖∑ l, (T₂ (F.a r l) - T₁ (F.a r l)) * (F.M.map T₂)⁻¹ l l'‖ ≤ 1/2 := fun r l' => by
    simp [ha]
  have key := hS E κ F H T₁ T₂ R (1/2) hT (fun i => ha _ _) hL hρ (by norm_num) hN hzY Gt hAA
  have hY0 : (fun r : Fin F.M1 => ∑ l, MvPowerSeries.C (T₂ (F.a r l) - T₁ (F.a r l)) *
      ∑ l', MvPowerSeries.C ((F.M.map T₂)⁻¹ l l') * frameCoord (H := H) l') = fun _ => 0 := by
    funext r; simp [ha]
  rw [hY0, evalSubst_restrictYZero] at key
  rw [← hk]
  have hmk : MvPowerSeries.map T₁ (restrictYZero Gt) = restrictYZero (MvPowerSeries.map T₁ Gt) := by
    ext J; simp only [MvPowerSeries.coeff_map, ResidualIndependence.WeightedTateMembership.coeff_restrictYZero]
  rw [hmk]; exact key

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

lemma totalDegree_map_le {R S : Type u} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    (P : MvPolynomial (Fin m) R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}
  {H : Type u} [NormedField H] [IsUltrametricDist H]

lemma isRestricted_map (T : E →+* H) (hT : ∀ y, ‖T y‖ = ‖y‖) {σ : Type} {g : MvPowerSeries σ E} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.map T g) := fun δ hδ => (hg δ hδ).subset fun I hI => by
  have : δ ≤ ‖MvPowerSeries.coeff I (MvPowerSeries.map T g)‖ := hI
  rw [MvPowerSeries.coeff_map, hT] at this; exact this

lemma isRestrictedRadius_coe_mvPolynomial (R : ℝ) (P : MvPolynomial (Fin m) E) : IsRestrictedRadius R (P : MvPowerSeries (Fin m) E) :=
  fun δ hδ => P.support.finite_toSet.subset fun I hI => by
    have hI' : δ ≤ ‖(P : MvPowerSeries (Fin m) E) I‖ * R ^ I.degree := hI
    by_contra hn
    have : MvPolynomial.coeff I P = 0 := MvPolynomial.notMem_support_iff.1 hn
    have h0 : (P : MvPowerSeries (Fin m) E) I = 0 := by
      rw [← this]; exact MvPolynomial.coeff_coe P I
    rw [h0, norm_zero, zero_mul] at hI'; linarith

lemma isRestrictedRadius_sub {R : ℝ} {f g : MvPowerSeries (Fin m) E} (hf : IsRestrictedRadius R f) (hg : IsRestrictedRadius R g) :
    IsRestrictedRadius R (f - g) := fun δ hδ => ((hf δ hδ).union (hg δ hδ)).subset fun I hI => by
  have hI' : δ ≤ ‖(f - g) I‖ * R ^ I.degree := hI
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn
  have h1 : ‖(f - g) I‖ ≤ max ‖f I‖ ‖g I‖ := by
    show ‖f I - g I‖ ≤ _
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
  have hw : 0 ≤ R ^ I.degree := by
    by_contra hw; push Not at hw
    have := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg ((f - g) I)) hw.le
    linarith
  have : ‖(f - g) I‖ * R ^ I.degree ≤ max (‖f I‖ * R ^ I.degree) (‖g I‖ * R ^ I.degree) := by
    rcases le_total ‖f I‖ ‖g I‖ with h | h
    · rw [max_eq_right h] at h1
      exact (mul_le_mul_of_nonneg_right h1 hw).trans (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact (mul_le_mul_of_nonneg_right h1 hw).trans (le_max_left _ _)
  have := lt_of_le_of_lt this (max_lt hn.1 hn.2)
  linarith

lemma finite_setOf_le_norm_coeff_map_of_isRestrictedRadius (T : E →+* H) (hT : ∀ y, ‖T y‖ = ‖y‖) {r : ℝ} {g : MvPowerSeries (Fin m) E}
    (hg : IsRestrictedRadius r g) (δ : ℝ) (hδ : 0 < δ) :
    {I : Fin m →₀ ℕ | δ ≤ ‖MvPowerSeries.coeff I (MvPowerSeries.map T g)‖ * r ^ (I.sum fun _ e => e)}.Finite :=
  (hg δ hδ).subset fun I hI => by
    have : δ ≤ ‖MvPowerSeries.coeff I (MvPowerSeries.map T g)‖ * r ^ (I.sum fun _ e => e) := hI
    rw [MvPowerSeries.coeff_map, hT] at this; exact this

lemma coe_mvPolynomial_map (T : E →+* H) (P : MvPolynomial (Fin m) E) :
    ((MvPolynomial.map T P : MvPolynomial (Fin m) H) : MvPowerSeries (Fin m) H) =
      MvPowerSeries.map T (P : MvPowerSeries (Fin m) E) := by
  ext J; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map]

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

noncomputable def idealCombination {d : ℕ} (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E)
    (q0 : Fin d → MvPowerSeries (Fin F.m) E) (s : Fin d) : MvPowerSeries (Fin F.m) E :=
  ∑ i, q s i * F.relationsAtZero i + q0 s * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1)

theorem residueNormModXZeroSubOne_linearSubst_sub_le (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) {d : ℕ} (β' : Fin d → Fin F.m →₀ ℕ) (G0' : Fin d → MvPolynomial (Fin F.m) E)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s))
    {κ₀ Bt r Γ : ℝ} (hκ₀ : 0 ≤ κ₀) (hBt : 0 ≤ Bt) (hr1 : 1 ≤ r) (hrR : r ≤ R) (hΓ : 0 ≤ Γ)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤ κ₀)
    (htB : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ Bt)
    (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : E →+* H)
    (hT : ∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) (ha : ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) (hL : F.AreLinkedOnGround T₁ T₂)
    (hN : ∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ r) (s : Fin d)
    (hγ : ∀ s', ‖MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹)
      (MvPolynomial.map T₁ (G0' s)))‖ ≤ Γ) :
    F.residueNormModXZeroSubOne T₂ ((linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s)) -
      ∑ s', MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s))) •
        MvPolynomial.map T₂ (G0' s') : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) ≤
      max Bt (Γ * κ₀) := by
  classical
  have hr0 : (0:ℝ) ≤ r := by linarith
  have hT₁ : ∀ y, ‖T₁ y‖ = ‖y‖ := fun y => (hT y).1
  have hT₂ : ∀ y, ‖T₂ y‖ = ‖y‖ := fun y => (hT y).2
  set N := (F.M.map T₁) * (F.M.map T₂)⁻¹ with hNdef
  set g := linearSubst N (MvPolynomial.map T₁ (G0' s)) with hg
  set γ : Fin d → H := fun s' => MvPolynomial.coeff (β' s') g with hγdef
  set tail : Fin d → MvPowerSeries (Fin F.m) E := fun s' => idealCombination F q q0 s' - (G0' s' : MvPowerSeries (Fin F.m) E)
    with htail
  have X01 : ((MvPowerSeries.X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H)) =
      ((MvPolynomial.X ⟨0, F.m_pos⟩ - 1 : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) := by
    rw [show ((MvPolynomial.X ⟨0, F.m_pos⟩ - 1 : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) =
      MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X ⟨0, F.m_pos⟩ - 1) from rfl, map_sub, map_one,
      show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X ⟨0, F.m_pos⟩ : MvPolynomial (Fin F.m) H) =
        MvPowerSeries.X ⟨0, F.m_pos⟩ from MvPolynomial.coe_X _]
  set W := evalSubst (MvPowerSeries.map T₁ (idealCombination F q q0 s)) (matrixLinearForms N) with hWdef
  have hW0 : F.residueNormModXZeroSubOne T₂ W = 0 := residueNormModXZeroSubOne_evalSubst_eq_zero F hS hR1 hρ (q s) (q0 s) (hq s) (hq0 s) H T₁ T₂ hT ha hL
    (fun l l' => (hN l l').trans hrR)
  have hz : ∀ l J, ‖MvPowerSeries.coeff J (matrixLinearForms N l)‖ ≤ r := norm_coeff_matrixLinearForms_le N hr0 hN
  have hGSR : ∀ s', IsRestrictedRadius R (idealCombination F q q0 s') := fun s' => by
    obtain ⟨_, _, _, h⟩ := exists_memRelationIdealWithUnit_restrictYZero_eq F hR1 hρ (q s') (q0 s') (hq s') (hq0 s'); exact h
  have hGSr : IsRestrictedRadius r (idealCombination F q q0 s) := isRestrictedRadius_of_le hr0 hrR (hGSR s)
  have hPr : IsRestrictedRadius r ((G0' s : MvPolynomial (Fin F.m) E) : MvPowerSeries (Fin F.m) E) := isRestrictedRadius_coe_mvPolynomial r _
  have hsumG := summable_evalSubst_coeff_terms (MvPowerSeries.map T₁ (idealCombination F q q0 s)) (matrixLinearForms N) hr1 hz
    (finite_setOf_le_norm_coeff_map_of_isRestrictedRadius T₁ hT₁ hGSr)
  have hsumT := summable_evalSubst_coeff_terms (MvPowerSeries.map T₁ (tail s)) (matrixLinearForms N) hr1 hz
    (finite_setOf_le_norm_coeff_map_of_isRestrictedRadius T₁ hT₁ (isRestrictedRadius_sub hGSr hPr))
  set B := evalSubst (MvPowerSeries.map T₁ (tail s)) (matrixLinearForms N) with hBdef
  have hPW : evalSubst (MvPowerSeries.map T₁ ((G0' s : MvPolynomial (Fin F.m) E) : MvPowerSeries (Fin F.m) E))
      (matrixLinearForms N) = W - B := by
    rw [hWdef, hBdef, ← evalSubst_sub _ _ _ hsumG hsumT, htail, ← map_sub, sub_sub_cancel]
  have hg1 : ((dehomogenize g : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) = W - B := by
    rw [← hPW, hg, dehomogenize_linearSubst, ← coe_mvPolynomial_map, ← evalSubst_coe_eq_aeval]
    congr 1
    funext a
    simp only [matrixLinearForms]
    rw [show ((∑ l, MvPolynomial.C (N a l) * dehomogVar l : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) =
      MvPolynomial.coeToMvPowerSeries.ringHom (∑ l, MvPolynomial.C (N a l) * dehomogVar l) from rfl, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]
    exact congrArg₂ (· * ·) (MvPolynomial.coe_C _) (coe_dehomogVar l)
  obtain ⟨Qg, hQg⟩ := exists_sub_dehomogenize_eq_mul_X_zero_sub_one F.m_pos g
  have hcoeg : (g : MvPowerSeries (Fin F.m) H) =
      W - B + (Qg : MvPowerSeries (Fin F.m) H) * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) := by
    have e : g = dehomogenize g + Qg * (MvPolynomial.X ⟨0, F.m_pos⟩ - 1) := by rw [← hQg]; ring
    rw [show (g : MvPowerSeries (Fin F.m) H) = MvPolynomial.coeToMvPowerSeries.ringHom g from rfl, e,
      map_add, map_mul,
      show MvPolynomial.coeToMvPowerSeries.ringHom (dehomogenize g) = ((dehomogenize g : MvPolynomial (Fin F.m) H) :
        MvPowerSeries (Fin F.m) H) from rfl, hg1, X01]
    rfl
  have hmapGS : ∀ s', MvPowerSeries.map T₂ (idealCombination F q q0 s') = ∑ i, MvPowerSeries.map T₂ (q s' i) *
      MvPowerSeries.map T₂ (F.relationsAtZero i) + MvPowerSeries.map T₂ (q0 s') * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) :=
    fun s' => by simp only [idealCombination, map_add, map_sum, map_mul, map_sub, map_one, MvPowerSeries.map_X]
  have hcoeG0 : ∀ s', ((MvPolynomial.map T₂ (G0' s') : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) =
      MvPowerSeries.map T₂ (idealCombination F q q0 s') - MvPowerSeries.map T₂ (tail s') := fun s' => by
    rw [coe_mvPolynomial_map, htail, map_sub, sub_sub_cancel]
  set A : Fin d → MvPowerSeries (Fin F.m) H := fun s' =>
    ∑ i, MvPowerSeries.map T₂ (q s' i) * MvPowerSeries.map T₂ (F.relationsAtZero i) with hAd
  set SA := ∑ s', MvPowerSeries.C (γ s') * A s' with hSAd
  set S0 := ∑ s', MvPowerSeries.C (γ s') * MvPowerSeries.map T₂ (q0 s') with hS0d
  set ST := ∑ s', MvPowerSeries.C (γ s') * MvPowerSeries.map T₂ (tail s') with hSTd
  set rem := g - ∑ s', γ s' • MvPolynomial.map T₂ (G0' s') with hremd
  have hsumrw : ∑ s', MvPolynomial.coeToMvPowerSeries.ringHom (γ s' • MvPolynomial.map T₂ (G0' s')) =
      SA + S0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) - ST := by
    rw [hSAd, hS0d, hSTd, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul,
      show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.C (γ s')) = MvPowerSeries.C (γ s') from
        MvPolynomial.coe_C _,
      show MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.map T₂ (G0' s')) =
        ((MvPolynomial.map T₂ (G0' s') : MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) from rfl,
      hcoeG0, hmapGS]
    ring
  have hrem : (rem : MvPowerSeries (Fin F.m) H) =
      W - B + (Qg : MvPowerSeries (Fin F.m) H) * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) -
        (SA + S0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) - ST) := by
    rw [show (rem : MvPowerSeries (Fin F.m) H) = MvPolynomial.coeToMvPowerSeries.ringHom rem from rfl, hremd,
      map_sub, map_sum, hsumrw]
    rw [show MvPolynomial.coeToMvPowerSeries.ringHom g = (g : MvPowerSeries (Fin F.m) H) from rfl, hcoeg]
  have hXr : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) H) :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub (by rw [MvPowerSeries.X]; exact isRestricted_monomial _ _) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C 1)
  obtain ⟨KW, hKW0, hKW⟩ := exists_bound_of_isRestrictedRadius (hGSR s)
  have hWb : ∀ J, ‖MvPowerSeries.coeff J W‖ ≤ KW := norm_coeff_evalSubst_le _ _ hr1 hKW0 hz fun I => by
    rw [MvPowerSeries.coeff_map, hT₁, ← degree_eq_sum]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR _) (norm_nonneg _)).trans (hKW I)
  have hCoeffBNormLe : ∀ J, ‖MvPowerSeries.coeff J B‖ ≤ Bt := norm_coeff_evalSubst_le _ _ hr1 hBt hz fun I => by
    rw [MvPowerSeries.coeff_map, hT₁, ← degree_eq_sum]; exact htB s I
  have hSTJ : ∀ J, ‖MvPowerSeries.coeff J ST‖ ≤ Γ * κ₀ := fun J => by
    rw [hSTd, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hΓ hκ₀) fun s' _ => ?_
    rw [MvPowerSeries.coeff_C_mul, norm_mul, MvPowerSeries.coeff_map, hT₂]
    exact mul_le_mul (hγ s') (ht2 s' J) (norm_nonneg _) hΓ
  have key : ∀ δ' : ℝ, 0 < δ' → F.residueNormModXZeroSubOne T₂ (rem : MvPowerSeries (Fin F.m) H) ≤ max δ' (max Bt (Γ * κ₀)) := by
    intro δ' hδ'
    obtain ⟨qW, q0W, hqW, hq0W, hWlt⟩ := exists_supNorm_lt_of_residueNormModXZeroSubOne_eq_zero F T₂ hW0 hδ'
    set qq : Fin F.nf → MvPowerSeries (Fin F.m) H := fun i =>
      qW i + ∑ s', MvPowerSeries.C (γ s') * MvPowerSeries.map T₂ (q s' i) with hqq
    set qq0 := q0W - (Qg : MvPowerSeries (Fin F.m) H) + S0 with hqq0
    have e1 : ∑ i, qq i * MvPowerSeries.map T₂ (F.relationsAtZero i) = ∑ i, qW i * MvPowerSeries.map T₂ (F.relationsAtZero i) + SA := by
      rw [hSAd, hqq]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hAd, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    set Rst := ∑ i, qW i * MvPowerSeries.map T₂ (F.relationsAtZero i) + q0W * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) with hRst
    have hRr : Desingularization.NonarchimedeanAnalysis.IsRestricted Rst := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add
      (isRestricted_sum _ _ fun i _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (hqW i) (isRestricted_map T₂ hT₂ (isRestricted_relationsAtZero F i)))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul hq0W hXr)
    obtain ⟨KR, hKR⟩ := bddAbove_norm_coeff_of_isRestricted hRr
    have hWrb : ∀ J, ‖MvPowerSeries.coeff J (W + Rst)‖ ≤ max KW KR := fun J => by
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hWb J) (hKR ⟨J, rfl⟩))
    have hWlt' : Desingularization.NonarchimedeanAnalysis.supNorm (W + Rst) < δ' := by rw [hRst, ← add_assoc]; exact hWlt
    have hWrJ : ∀ J, ‖MvPowerSeries.coeff J (W + Rst)‖ < δ' := fun J =>
      lt_of_le_of_lt (le_ciSup ⟨max KW KR, by rintro _ ⟨J', rfl⟩; exact hWrb J'⟩ J) hWlt'
    have etot : (rem : MvPowerSeries (Fin F.m) H) + ∑ i, qq i * MvPowerSeries.map T₂ (F.relationsAtZero i) +
        qq0 * (MvPowerSeries.X ⟨0, F.m_pos⟩ - 1) = (W + Rst) - B + ST := by
      rw [hrem, e1, hqq0, hRst]; ring
    refine residueNormModXZeroSubOne_le F T₂ _ qq qq0 (fun i => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (hqW i)
      (isRestricted_sum _ _ fun s' _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
        (isRestricted_map T₂ hT₂ (isRestricted_of_isRestrictedRadius hR1 (hq s' i)))))
      (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_add (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub hq0W
        (isRestricted_of_isRestrictedRadius le_rfl (isRestrictedRadius_coe_mvPolynomial 1 Qg)))
        (isRestricted_sum _ _ fun s' _ => Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _)
          (isRestricted_map T₂ hT₂ (isRestricted_of_isRestrictedRadius hR1 (hq0 s')))))
      (le_max_of_le_left hδ'.le) fun J => ?_
    rw [etot, map_add, map_sub, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact le_max_of_le_left (hWrJ J).le
      · rw [norm_neg]; exact le_max_of_le_right (le_max_of_le_left (hCoeffBNormLe J))
    · exact le_max_of_le_right (le_max_of_le_right (hSTJ J))
  have hY0 : 0 ≤ max Bt (Γ * κ₀) := le_max_of_le_left hBt
  by_contra hlt
  push Not at hlt
  set X := F.residueNormModXZeroSubOne T₂ (rem : MvPowerSeries (Fin F.m) H)
  have h1 := key ((X + max Bt (Γ * κ₀)) / 2) (by linarith)
  rw [max_eq_left (by linarith)] at h1
  linarith

theorem norm_coeff_linearSubst_sub_le_of_preservesOrthonormal (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit) {d : ℕ}
    (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β' : Fin d → Fin F.m →₀ ℕ)
    (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β' s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β' s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s))
    {κ₀ Bt r Γ : ℝ} (hκ₀ : 0 ≤ κ₀) (hBt : 0 ≤ Bt) (hr1 : 1 ≤ r) (hrR : r ≤ R) (hΓ : 0 ≤ Γ)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤ κ₀)
    (htB : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ Bt)
    (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T₁ T₂ : E →+* H)
    (hT : ∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) (ha : ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) (hL : F.AreLinkedOnGround T₁ T₂)
    (hON : F.PreservesOrthonormalWithUnit T₂)
    (hN : ∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ r) (s : Fin d)
    (hγ : ∀ s', ‖MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹)
      (MvPolynomial.map T₁ (G0' s)))‖ ≤ Γ) (α : Fin F.m →₀ ℕ) :
    ‖MvPolynomial.coeff α (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s)) -
      ∑ s', MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s))) •
        MvPolynomial.map T₂ (G0' s'))‖ ≤ max Bt (Γ * κ₀) := by
  classical
  have hb := residueNormModXZeroSubOne_linearSubst_sub_le F hS β' G0' hR1 hρ q q0 hq hq0 hκ₀ hBt hr1 hrR hΓ ht2 htB H T₁ T₂ hT ha hL hN s hγ
  set N := (F.M.map T₁) * (F.M.map T₂)⁻¹ with hNdef
  set g := linearSubst N (MvPolynomial.map T₁ (G0' s)) with hg
  set rem := g - ∑ s', MvPolynomial.coeff (β' s') g • MvPolynomial.map T₂ (G0' s') with hremd
  by_cases hα : α ∈ rem.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hα, norm_zero]; exact le_max_of_le_left hBt
  set S := rem.support with hSd
  let e := S.equivFin
  let a : Fin S.card → Fin F.m →₀ ℕ := fun r => (e.symm r).1
  have ha_inj : Function.Injective a := fun r1 r2 h12 => e.symm.injective (Subtype.ext h12)
  have hpivrem : ∀ t, MvPolynomial.coeff (β' t) rem = 0 := by
    intro t
    rw [hremd, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, hpiv, smul_eq_mul, apply_ite T₂, map_one,
      map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have hnp : ∀ r t, a r ≠ β' t := fun r t h => by
    have hm : a r ∈ S := (e.symm r).2
    rw [h] at hm; exact (MvPolynomial.mem_support_iff.1 hm) (hpivrem t)
  have hremdeg : rem.totalDegree ≤ F.dg := by
    rw [hremd]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_linearSubst_le _ _).trans ((totalDegree_map_le _ _).trans (hdeg s))
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s' _ => ?_)
      exact (MvPolynomial.totalDegree_smul_le _ _).trans ((totalDegree_map_le _ _).trans (hdeg s'))
  have hdegA : ∀ r, ((a r).sum fun _ e => e) ≤ F.dg := fun r =>
    (MvPolynomial.le_totalDegree (e.symm r).2).trans hremdeg
  have hc : ∀ r, CoeffNormLeOne (MvPowerSeries.monomial (a r) (1 : E)) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPowerSeries.monomial (a r) (1 : E)) :=
    fun r => ⟨fun I => by rw [MvPowerSeries.coeff_monomial]; split_ifs <;> simp, isRestricted_monomial _ _⟩
  have hON' := hON S.card (fun r => MvPowerSeries.monomial (a r) (1 : E)) hc
    (fun b r => norm_le_residueNormModXZeroSubOne_of_not_pivot F h Gb β' hsp a ha_inj hnp hdegA b r) (fun r => MvPolynomial.coeff (a r) rem)
    (e ⟨α, hα⟩)
  have hae : a (e ⟨α, hα⟩) = α := by simp [a]
  rw [hae] at hON'
  have hmono : ∀ (β : Fin F.m →₀ ℕ) (c : H), MvPowerSeries.C c * MvPowerSeries.map T₂
      (MvPowerSeries.monomial β (1 : E)) = MvPowerSeries.monomial β c := by
    intro β c; ext J
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_monomial,
      MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  have hsum : ∑ r, MvPowerSeries.C (MvPolynomial.coeff (a r) rem) * MvPowerSeries.map T₂
      (MvPowerSeries.monomial (a r) (1 : E)) = (rem : MvPowerSeries (Fin F.m) H) := by
    simp only [hmono]
    rw [Equiv.sum_comp e.symm (fun x : S => MvPowerSeries.monomial x.1 (MvPolynomial.coeff x.1 rem)),
      Finset.sum_coe_sort S (fun x => MvPowerSeries.monomial x (MvPolynomial.coeff x rem))]
    conv_rhs => rw [rem.as_sum]
    rw [show ((∑ v ∈ rem.support, MvPolynomial.monomial v (MvPolynomial.coeff v rem) :
        MvPolynomial (Fin F.m) H) : MvPowerSeries (Fin F.m) H) = MvPolynomial.coeToMvPowerSeries.ringHom
        (∑ v ∈ rem.support, MvPolynomial.monomial v (MvPolynomial.coeff v rem)) from rfl, map_sum]
    exact Finset.sum_congr rfl fun v _ => (MvPolynomial.coe_monomial _ _).symm
  rw [hsum] at hON'
  exact hON'.trans hb

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

lemma areLinkedOnGround_symm {H : Type u} [NormedField H] {T₁ T₂ : E →+* H} (h : F.AreLinkedOnGround T₁ T₂) : F.AreLinkedOnGround T₂ T₁ := by
  obtain ⟨h1, r, hr, h2⟩ := h
  exact ⟨fun i => (h1 i).symm, r, hr, fun c => by rw [norm_sub_rev]; exact h2 c⟩

lemma areLinkedOnGround_comp {H H' : Type u} [NormedField H] [NormedField H'] {T₁ T₂ : E →+* H} (ι : H →+* H')
    (hι : ∀ y, ‖ι y‖ = ‖y‖) (h : F.AreLinkedOnGround T₁ T₂) : F.AreLinkedOnGround (ι.comp T₁) (ι.comp T₂) := by
  obtain ⟨h1, r, hr, h2⟩ := h
  exact ⟨fun i => by simp [h1 i], r, hr, fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, hι]; exact h2 c⟩

lemma map_inv_of_isUnit_det {H H' : Type u} [Field H] [Field H'] {m : ℕ} (ι : H →+* H') (A : Matrix (Fin m) (Fin m) H)
    (hA : IsUnit A.det) : (A.map ι)⁻¹ = A⁻¹.map ι :=
  Matrix.inv_eq_right_inv (map_mul_map_inv_eq_one ι A hA)

theorem norm_coeff_linearSubst_sub_le_of_forall_complete [CharP E p] (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit) {d : ℕ}
    (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β' : Fin d → Fin F.m →₀ ℕ)
    (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β' s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β' s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s))
    {κ₀ Bt r Γ : ℝ} (hκ₀ : 0 ≤ κ₀) (hBt : 0 ≤ Bt) (hr1 : 1 ≤ r) (hrR : r ≤ R) (hΓ : 0 ≤ Γ)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤ κ₀)
    (htB : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ Bt)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T)
    (H : Type u) [NormedField H] [IsUltrametricDist H] (T₁ T₂ : E →+* H)
    (hT : ∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) (ha : ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) (hL : F.AreLinkedOnGround T₁ T₂)
    (hN : ∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ r) (s : Fin d)
    (hγ : ∀ s', ‖MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹)
      (MvPolynomial.map T₁ (G0' s)))‖ ≤ Γ) (α : Fin F.m →₀ ℕ) :
    ‖MvPolynomial.coeff α (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s)) -
      ∑ s', MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s))) •
        MvPolynomial.map T₂ (G0' s'))‖ ≤ max Bt (Γ * κ₀) := by
  classical
  let ι : H →+* UniformSpace.Completion H := UniformSpace.Completion.coeRingHom
  have hι : ∀ y, ‖ι y‖ = ‖y‖ := fun y => UniformSpace.Completion.norm_coe y
  have hM : IsLowerTriangular F.M := F.tri
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hu₂ : IsUnit (F.M.map T₂).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular (isLowerTriangular_map hM T₂) (map_apply_diag_ne_zero hMd T₂))
  have hNc : (F.M.map (ι.comp T₁)) * (F.M.map (ι.comp T₂))⁻¹ = ((F.M.map T₁) * (F.M.map T₂)⁻¹).map ι := by
    rw [show F.M.map (ι.comp T₁) = (F.M.map T₁).map ι from (Matrix.map_map).symm,
      show F.M.map (ι.comp T₂) = (F.M.map T₂).map ι from (Matrix.map_map).symm,
      map_inv_of_isUnit_det ι _ hu₂, Matrix.map_mul]
  have hsubs : ∀ P : MvPolynomial (Fin F.m) E, linearSubst ((F.M.map (ι.comp T₁)) * (F.M.map (ι.comp T₂))⁻¹)
      (MvPolynomial.map (ι.comp T₁) P) = MvPolynomial.map ι (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹)
      (MvPolynomial.map T₁ P)) := fun P => by
    rw [map_linearSubst, hNc, MvPolynomial.map_map]
  have key := norm_coeff_linearSubst_sub_le_of_preservesOrthonormal F hS h Gb β' hsp G0' hpiv hdeg hR1 hρ q q0 hq hq0 hκ₀ hBt hr1 hrR hΓ ht2 htB
    (UniformSpace.Completion H) (ι.comp T₁) (ι.comp T₂)
    (fun y => ⟨by rw [RingHom.comp_apply, hι, (hT y).1], by rw [RingHom.comp_apply, hι, (hT y).2]⟩)
    (fun r l => by simp [ha r l]) (areLinkedOnGround_comp F ι hι hL)
    (hON _ (ι.comp T₂) fun y => by rw [RingHom.comp_apply, hι, (hT y).2])
    (fun l l' => by rw [hNc, Matrix.map_apply, hι]; exact hN l l') s
    (fun s' => by rw [hsubs, MvPolynomial.coeff_map, hι]; exact hγ s') α
  rw [hsubs] at key
  simp only [MvPolynomial.coeff_map] at key
  have e : ∀ P : MvPolynomial (Fin F.m) H,
      ‖MvPolynomial.coeff α (MvPolynomial.map ι P)‖ = ‖MvPolynomial.coeff α P‖ := fun P => by
    rw [MvPolynomial.coeff_map, hι]
  have hpoly : MvPolynomial.map ι (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s))) -
      ∑ x, ι (MvPolynomial.coeff (β' x) (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s)))) •
        MvPolynomial.map (ι.comp T₂) (G0' x) =
      MvPolynomial.map ι (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s)) -
      ∑ s', MvPolynomial.coeff (β' s') (linearSubst ((F.M.map T₁) * (F.M.map T₂)⁻¹) (MvPolynomial.map T₁ (G0' s))) •
        MvPolynomial.map T₂ (G0' s')) := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul_eq_apply_smul_map, MvPolynomial.map_map]
  rw [hpoly] at key
  rw [← e]
  exact key

end

section
variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

theorem exists_pivotBasis_and_restricted_lifts (hL : ExistsLiftOfRelationsXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit) :
    ∃ (d : ℕ) (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin F.m →₀ ℕ)
      (G0' : Fin d → MvPolynomial (Fin F.m) E) (R : ℝ) (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E)
      (q0 : Fin d → MvPowerSeries (Fin F.m) E) (β₀ c : ℝ),
      (∀ s, Gb s ∈ F.Ibar) ∧ (∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s) ∧
      (∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0) ∧
      (∀ s, (G0' s).totalDegree ≤ F.dg) ∧ (∀ s I, ‖MvPolynomial.coeff I (G0' s)‖ ≤ 1) ∧
      (∀ s, Desingularization.NonarchimedeanAnalysis.IsReduction (G0' s : MvPowerSeries (Fin F.m) E) (Gb s)) ∧
      1 < R ∧ F.ρ * R < 1 ∧ (∀ s i, IsRestrictedRadius R (q s i)) ∧ (∀ s, IsRestrictedRadius R (q0 s)) ∧
      0 < β₀ ∧ 0 ≤ c ∧ c < 1 ∧
      (∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤
        max (Real.exp (-β₀)) c) ∧
      ∀ r, 1 ≤ r → r ≤ R → ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
        r ^ I.degree ≤ max (Real.exp (-β₀)) (c * r ^ F.dg) := by
  classical
  set R₀ : ℝ := 2 / (1 + max F.ρ 0) with hR₀
  have hm0 : 0 ≤ max F.ρ 0 := le_max_right _ _
  have hm1 : max F.ρ 0 < 1 := max_lt F.ρ_lt one_pos
  have hR₀1 : 1 < R₀ := by rw [hR₀, lt_div_iff₀ (by linarith)]; linarith
  have hρR₀ : F.ρ * R₀ < 1 := by
    have : F.ρ * R₀ ≤ max F.ρ 0 * R₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    refine lt_of_le_of_lt this ?_
    rw [hR₀, mul_div_assoc', div_lt_one (by linarith)]; linarith
  obtain ⟨d, Gb, β, hGbI, hp, hsp⟩ := exists_pivotBasis_reducedIdeal F h
  obtain ⟨β₀, R'', G0, G1, hβ₀, hR''1, hR''R, hs⟩ := hL E κ F R₀ h hR₀1 d Gb hGbI
  obtain ⟨G0', c, hc0, hc1, hdeg', hint', hred', hpiv', hcorr, hcorrdeg⟩ := exists_pivot_normalized_lift Gb β hp
    (fun s => ((h _).1 (hGbI s)).1) G0 (fun s => (hs s).1) (fun s I => (hs s).2.1 I) (fun s => (hs s).2.2.1)
  have hρR'' : F.ρ * R'' < 1 := by
    rcases le_or_gt F.ρ 0 with hρ0 | hρ0
    · nlinarith
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR''R hρ0.le) hρR₀
  choose q q0 hq hq0 hGS using fun s => (hs s).2.2.2.1
  have hGSeq : ∀ s, idealCombination F q q0 s = (G0 s : MvPowerSeries (Fin F.m) E) + G1 s := fun s => (hGS s).symm
  have hGSR : ∀ s, IsRestrictedRadius R'' (idealCombination F q q0 s) := fun s => by
    obtain ⟨_, _, _, hh⟩ := exists_memRelationIdealWithUnit_restrictYZero_eq F hR''1.le hρR'' (q s) (q0 s) (hq s) (hq0 s); exact hh
  have hG1R : ∀ s, IsRestrictedRadius R'' (G1 s) := fun s => by
    have : G1 s = idealCombination F q q0 s - (G0 s : MvPowerSeries (Fin F.m) E) := by rw [hGSeq]; ring
    rw [this]; exact isRestrictedRadius_sub (hGSR s) (isRestrictedRadius_coe_mvPolynomial _ _)
  have hG1b : ∀ s I, ‖MvPowerSeries.coeff I (G1 s)‖ * R'' ^ I.degree ≤ Real.exp (-β₀) := fun s I => by
    obtain ⟨K, _, hK⟩ := exists_bound_of_isRestrictedRadius (hG1R s)
    exact (le_ciSup (f := fun I => ‖G1 s I‖ * R'' ^ I.degree) ⟨K, by rintro _ ⟨J, rfl⟩; exact hK J⟩ I).trans
      (hs s).2.2.2.2
  have htail : ∀ s, idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E) =
      G1 s + ((G0 s - G0' s : MvPolynomial (Fin F.m) E) : MvPowerSeries (Fin F.m) E) := fun s => by
    rw [hGSeq, show ((G0 s - G0' s : MvPolynomial (Fin F.m) E) : MvPowerSeries (Fin F.m) E) =
      MvPolynomial.coeToMvPowerSeries.ringHom (G0 s - G0' s) from rfl, map_sub]
    show _ = G1 s + (((G0 s : MvPolynomial _ E) : MvPowerSeries _ E) - ((G0' s : MvPolynomial _ E) : MvPowerSeries _ E))
    ring
  refine ⟨d, Gb, β, G0', R'', q, q0, β₀, c, hGbI, hsp, hpiv', hdeg', hint', hred', hR''1, hρR'', hq, hq0,
    hβ₀, hc0, hc1, fun s I => ?_, fun r hr1 hrR s I => ?_⟩
  · rw [htail, map_add, MvPolynomial.coeff_coe]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (hcorr s I))
    exact le_trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR''1.le)) (hG1b s I)
  · rw [htail, map_add, MvPolynomial.coeff_coe]
    have hr0 : (0:ℝ) ≤ r := by linarith
    have hw : 0 ≤ r ^ I.degree := pow_nonneg hr0 _
    have h1 : ‖MvPowerSeries.coeff I (G1 s)‖ * r ^ I.degree ≤ Real.exp (-β₀) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrR _) (norm_nonneg _)).trans (hG1b s I)
    have h2 : ‖MvPolynomial.coeff I (G0 s - G0' s)‖ * r ^ I.degree ≤ c * r ^ F.dg := by
      by_cases hz : MvPolynomial.coeff I (G0 s - G0' s) = 0
      · rw [hz, norm_zero, zero_mul]; exact mul_nonneg hc0 (pow_nonneg hr0 _)
      · exact mul_le_mul (hcorr s I) (pow_le_pow_right₀ hr1 (by rw [degree_eq_sum]; exact hcorrdeg s I hz)) hw hc0
    calc ‖MvPowerSeries.coeff I (G1 s) + MvPolynomial.coeff I (G0 s - G0' s)‖ * r ^ I.degree
        ≤ max ‖MvPowerSeries.coeff I (G1 s)‖ ‖MvPolynomial.coeff I (G0 s - G0' s)‖ * r ^ I.degree :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw
      _ = max (‖MvPowerSeries.coeff I (G1 s)‖ * r ^ I.degree)
          (‖MvPolynomial.coeff I (G0 s - G0' s)‖ * r ^ I.degree) := max_mul_of_nonneg _ _ hw
      _ ≤ _ := max_le_max h1 h2

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal Topology
open Filter


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}

lemma eq_zero_of_eventually_norm_le_lt_one (hc : ScaledUltralimitData H t U K Rg π) (x : Rg) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (h : ∀ᶠ n in (U : Filter ℕ), ‖(x : ∀ n, H n) n‖ ≤ c) : π x = 0 := by
  have hct : Tendsto (fun n => c ^ (1 / t n)) U (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one c (by linarith) hc1).comp (tendsto_one_div_atTop hc.tpos hc.t0)
  have hsq : Tendsto (fun n => ‖(x : ∀ n, H n) n‖ ^ (1 / t n)) U (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hct
      (Eventually.of_forall fun n => Real.rpow_nonneg (norm_nonneg _) _)
      (h.mono fun n hn => Real.rpow_le_rpow (norm_nonneg _) hn (by have := hc.tpos n; positivity))
  exact norm_eq_zero.1 (tendsto_nhds_unique (hc.lim x) hsq)

lemma spanMap_eq_span_map_of_pivotBasis {κ' K' : Type u} [Field κ'] [Field K'] (φ : κ' →+* K') {m d : ℕ}
    (J : Set (MvPolynomial (Fin m) κ')) (Gb : Fin d → MvPolynomial (Fin m) κ') (β : Fin d → Fin m →₀ ℕ)
    (hGbJ : ∀ s, Gb s ∈ J) (hsp : ∀ Q ∈ J, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s) :
    spanMap φ J = Submodule.span K' (Set.range fun s => MvPolynomial.map φ (Gb s)) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hsp Q hQ, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul_eq_apply_smul_map]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨Gb s, hGbJ s, rfl⟩

variable {p : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u} [Field κ]
  (F : FrobeniusFiniteFrame p E κ)

theorem linearSubst_map_mem_span_residueFieldHom (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T)
    {d : ℕ} (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin F.m →₀ ℕ)
    (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s)) {β₀ c : ℝ} (hc0 : 0 ≤ c)
    (hκ1 : max (Real.exp (-β₀)) c < 1)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤
      max (Real.exp (-β₀)) c)
    (htB : ∀ r, 1 ≤ r → r ≤ R → ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ max (Real.exp (-β₀)) (c * r ^ F.dg))
    (hc : ScaledUltralimitData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (ha : ∀ n r l, T₁ n (F.a r l) = T₂ n (F.a r l)) (hL : ∀ n, F.AreLinkedOnGround (T₁ n) (T₂ n))
    (τR : Matrix (Fin F.m) (Fin F.m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
    (hτb : ∀ n a l, ‖(F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) a l‖ ≤ Real.exp (t n))
    (htR : ∀ n, Real.exp (t n) ≤ R)
    (Gt : Fin d → MvPolynomial (Fin F.m) (normValuationSubring E)) (hGt : ∀ s, MvPolynomial.map (normValuationSubring E).subtype (Gt s) = G0' s)
    (hGtr : ∀ s, MvPolynomial.map (IsLocalRing.residue (normValuationSubring E)) (Gt s) = Gb s) (s : Fin d) :
    linearSubst (τR.map π) (MvPolynomial.map (residueFieldHom hc T₁ hT₁) (Gb s)) ∈
      Submodule.span K (Set.range fun s' => MvPolynomial.map (residueFieldHom hc T₂ hT₂) (Gb s')) := by
  classical
  set κ₀ := max (Real.exp (-β₀)) c with hκ₀d
  have hκ₀ : 0 ≤ κ₀ := le_max_of_le_right hc0
  set L₁ := MvPolynomial.map (valuationSubringHom hc T₁ hT₁) (Gt s) with hL₁
  set γR : Fin d → Rg := fun s' => MvPolynomial.coeff (β s') (linearSubst τR L₁) with hγR
  set Rem := linearSubst τR L₁ - ∑ s', γR s' • MvPolynomial.map (valuationSubringHom hc T₂ hT₂) (Gt s') with hRem
  have e1 : ∀ n, MvPolynomial.map (evalRingHom Rg n) (linearSubst τR L₁) =
      linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s)) := fun n => by
    rw [map_linearSubst, hτ, hL₁, map_evalRingHom_map_valuationSubringHom, hGt]
  have hγn : ∀ n s', evalRingHom Rg n (γR s') = MvPolynomial.coeff (β s')
      (linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s))) := fun n s' => by
    rw [← e1, MvPolynomial.coeff_map]
  have hRemn : ∀ n, MvPolynomial.map (evalRingHom Rg n) Rem =
      linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) (MvPolynomial.map (T₁ n) (G0' s)) -
      ∑ s', MvPolynomial.coeff (β s') (linearSubst (F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
        (MvPolynomial.map (T₁ n) (G0' s))) • MvPolynomial.map (T₂ n) (G0' s') := fun n => by
    rw [hRem, map_sub, map_sum, e1]
    congr 1
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [map_smul_eq_apply_smul_map, map_evalRingHom_map_valuationSubringHom, hGt, hγn]
  choose Cs hCs using fun s' => (hc.mem _).1 (γR s').2
  set C := ∑ s', |Cs s'| with hC
  have hγb : ∀ n s', ‖evalRingHom Rg n (γR s')‖ ≤ Real.exp (C * t n) := fun n s' => by
    refine (hCs s' n).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (hc.tpos n).le))
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun s' => |Cs s'|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ s'))
  have hlev : ∀ n α, ‖MvPolynomial.coeff α (MvPolynomial.map (evalRingHom Rg n) Rem)‖ ≤
      max (max (Real.exp (-β₀)) (c * Real.exp (t n) ^ F.dg)) (Real.exp (C * t n) * κ₀) := fun n α => by
    have hr1 : 1 ≤ Real.exp (t n) := Real.one_le_exp (hc.tpos n).le
    rw [hRemn]
    exact norm_coeff_linearSubst_sub_le_of_forall_complete F hS h Gb β hsp G0' hpiv hdeg hR1 hρ q q0 hq hq0 hκ₀
      (le_max_of_le_left (Real.exp_pos _).le) hr1 (htR n) (Real.exp_pos _).le ht2
      (htB _ hr1 (htR n)) hON (H n) (T₁ n) (T₂ n) (fun y => ⟨hT₁ n y, hT₂ n y⟩) (ha n) (hL n) (hτb n) s
      (fun s' => by rw [← hγn]; exact hγb n s') α
  set lam := (1 + κ₀) / 2 with hlam
  have hκl : κ₀ < lam := by rw [hlam]; linarith
  have hl1 : lam < 1 := by rw [hlam]; linarith
  have hT1 : Tendsto (fun n => c * Real.exp (t n) ^ F.dg) U (𝓝 c) := by
    have := ((Real.continuous_exp.tendsto 0).comp hc.t0).pow F.dg
    simpa using this.const_mul c
  have hT2 : Tendsto (fun n => Real.exp (C * t n) * κ₀) U (𝓝 κ₀) := by
    have h0 : Tendsto (fun n => C * t n) U (𝓝 0) := by simpa using hc.t0.const_mul C
    have := ((Real.continuous_exp.tendsto 0).comp h0).mul_const κ₀
    simpa using this
  have ev1' := hT1.eventually (Iio_mem_nhds (lt_of_le_of_lt (le_max_right _ _) hκl))
  have ev2' := hT2.eventually (Iio_mem_nhds hκl)
  have hRem0 : MvPolynomial.map π Rem = 0 := by
    ext α
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    refine eq_zero_of_eventually_norm_le_lt_one hc _ lam (by linarith) hl1 ?_
    filter_upwards [ev1', ev2'] with n hn1 hn2
    have := hlev n α
    rw [MvPolynomial.coeff_map] at this
    refine this.trans (max_le (max_le ?_ hn1.le) hn2.le)
    exact (le_max_left _ _).trans hκl.le
  have hsplit : linearSubst τR L₁ = Rem + ∑ s', γR s' • MvPolynomial.map (valuationSubringHom hc T₂ hT₂) (Gt s') := by
    rw [hRem]; ring
  have := congrArg (MvPolynomial.map π) hsplit
  rw [map_add, hRem0, zero_add, map_linearSubst, map_sum, hL₁, map_proj_map_valuationSubringHom, hGtr] at this
  rw [this]
  refine Submodule.sum_mem _ fun s' _ => ?_
  rw [map_smul_eq_apply_smul_map, map_proj_map_valuationSubringHom, hGtr]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal Topology
open Filter


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K}
variable {p : ℕ} [Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u}
  [Field κ] (F : FrobeniusFiniteFrame p E κ)

theorem norm_ultralimit_transitionMatrix_le_one (hUnitriangularNormLeOne : UnitriangularNormLeOneOfDiagonalTwist.{u} p) (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T) (hW : IsWound F.Ibar)
    {d : ℕ} (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin F.m →₀ ℕ)
    (hGbI : ∀ s, Gb s ∈ F.Ibar) (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    {R : ℝ} (hR1 : 1 ≤ R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s)) {β₀ c : ℝ} (hc0 : 0 ≤ c)
    (hκ1 : max (Real.exp (-β₀)) c < 1)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤
      max (Real.exp (-β₀)) c)
    (htB : ∀ r, 1 ≤ r → r ≤ R → ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ max (Real.exp (-β₀)) (c * r ^ F.dg))
    (Gt : Fin d → MvPolynomial (Fin F.m) (normValuationSubring E)) (hGt : ∀ s, MvPolynomial.map (normValuationSubring E).subtype (Gt s) = G0' s)
    (hGtr : ∀ s, MvPolynomial.map (IsLocalRing.residue (normValuationSubring E)) (Gt s) = Gb s)
    {e : ℕ} (hc : ScaledUltralimitData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n) (b₁ : ∀ n, Fin e → H n) (μ : ℕ → ℝ)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (ha : ∀ n r l, T₁ n (F.a r l) = T₂ n (F.a r l)) (hL : ∀ n, F.AreLinkedOnGround (T₁ n) (T₂ n))
    (hμt : ∀ n, μ n ≤ t n) (hμl : Tendsto (fun n => μ n / t n) U (𝓝 0))
    (ha₁ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ n (F.u s)) (b₁ n)) (Real.exp (μ n)))
    (τR τ'R : Matrix (Fin F.m) (Fin F.m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹)
    (hτ' : ∀ n, τ'R.map (evalRingHom Rg n) = F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹)
    (hτb : ∀ n a l, ‖(F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) a l‖ ≤ Real.exp (t n))
    (hτb' : ∀ n a l, ‖(F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹) a l‖ ≤ Real.exp (t n))
    (htR : ∀ n, Real.exp (t n) ≤ R) :
    ∀ a l, ‖π (τR a l)‖ ≤ 1 := by
  classical
  have := charP_normResidueField (E := E) p
  have hMd : ∀ a, F.M a a ≠ 0 := fun a => (F.diag a).2
  have hM : IsLowerTriangular F.M := F.tri
  have hPB := isPBasis_residue_pBasisInValuationSubring p F.opb
  have hBdd : TotalDegreeBounded F.Ibar := ⟨F.dg, fun G hG => ((h G).1 hG).1⟩
  have hroots := exists_norm_eq_and_forall_exists_pow_pow_eq p hc T₁ hT₁ F.P F.perf F.onto
  have hnorm : ∀ x, x ≠ 0 → ‖residueFieldHom hc T₁ hT₁ x‖ = 1 ∧ ‖residueFieldHom hc T₂ hT₂ x‖ = 1 := fun x hx =>
    ⟨norm_residueFieldHom_of_ne_zero hc T₁ hT₁ x hx, norm_residueFieldHom_of_ne_zero hc T₂ hT₂ x hx⟩
  have hb : ∀ s n, ‖b₁ n s‖ ≤ Real.exp (0 * t n) := fun s n => by
    rw [zero_mul, Real.exp_zero]; exact (ha₁ n).1 (Sum.inr s)
  let b₁R : Fin e → Rg := fun s => ofBound hc (fun n => b₁ n s) 0 (hb s)
  let w : Fin F.j ⊕ Fin e → Rg := Sum.elim (fun s => valuationSubringHom hc T₁ hT₁ (pBasisInValuationSubring p F.opb s)) b₁R
  have hw : ∀ n, (fun i => evalRingHom Rg n (w i)) = Sum.elim (fun s => T₁ n (F.u s)) (b₁ n) :=
    fun n => by funext i; cases i <;> rfl
  have hopb0 := isOrthonormalPBasis_of_isAlmostOrthonormalPBasis p hc w μ hμt hμl (fun n => by rw [hw n]; exact ha₁ n)
  have hwK : (fun i => π (w i)) = Sum.elim
      (fun s => residueFieldHom hc T₁ hT₁ (IsLocalRing.residue (normValuationSubring E) (pBasisInValuationSubring p F.opb s)))
      (fun s => π (b₁R s)) := by funext i; cases i <;> rfl
  rw [hwK] at hopb0
  have hu : ∀ (T : ∀ n, E →+* H n) n, IsUnit (F.M.map (T n)).det := fun T n =>
    isUnit_iff_ne_zero.2 (det_ne_zero_of_isLowerTriangular (isLowerTriangular_map hM (T n)) (map_apply_diag_ne_zero hMd (T n)))
  have hτ1 : τ'R * τR = 1 := matrix_ext_of_map_evalRingHom fun n => by
    rw [Matrix.map_mul, hτ, hτ', Matrix.mul_assoc, ← Matrix.mul_assoc (F.M.map (T₁ n))⁻¹,
      Matrix.nonsing_inv_mul _ (hu T₁ n), Matrix.one_mul, Matrix.mul_nonsing_inv _ (hu T₂ n),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hττ' : τ'R.map π * τR.map π = 1 := by
    rw [← Matrix.map_mul, hτ1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hTauEqZeroOfLt : ∀ a l, a < l → τR a l = 0 := fun a l hal => ext_evalRingHom fun n => by
    have := congrFun (congrFun (hτ n) a) l
    rw [Matrix.map_apply] at this
    rw [this, isLowerTriangular_mul (isLowerTriangular_map hM (T₁ n)) (isLowerTriangular_inv (isLowerTriangular_map hM (T₂ n)) (map_apply_diag_ne_zero hMd (T₂ n))) a l hal,
      map_zero]
  have hdiagn : ∀ n a, ‖(F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) a a‖ = 1 := fun n a => by
    have hi := isLowerTriangular_inv (isLowerTriangular_map hM (T₂ n)) (map_apply_diag_ne_zero hMd (T₂ n))
    rw [mul_apply_diag_of_isLowerTriangular (isLowerTriangular_map hM (T₁ n)) hi]
    have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv _ (hu T₂ n)) a) a
    rw [mul_apply_diag_of_isLowerTriangular (isLowerTriangular_map hM (T₂ n)) hi, Matrix.one_apply_eq] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, norm_one] at h3
    rw [norm_mul]
    simp only [Matrix.map_apply] at h3 ⊢
    rw [hT₁, ← hT₂ n]; exact h3
  have hdiag1 : ∀ a, ‖π (τR a a)‖ = 1 := fun a => norm_apply_eq_of_eventually_rpow_eq hc.lim _ 1 (Eventually.of_forall fun n => by
    have := congrFun (congrFun (hτ n) a) a
    rw [Matrix.map_apply] at this
    rw [← evalRingHom_apply, this, hdiagn, Real.one_rpow])
  have e12 := map_linearSubst_spanMap_eq_spanMap (residueFieldHom hc T₁ hT₁) (residueFieldHom hc T₂ hT₂) F.Ibar
    (fun s => MvPolynomial.map (residueFieldHom hc T₁ hT₁) (Gb s)) (fun s => MvPolynomial.map (residueFieldHom hc T₂ hT₂) (Gb s))
    (τR.map π) (τ'R.map π) hττ' (spanMap_eq_span_map_of_pivotBasis _ F.Ibar Gb β hGbI hsp) (spanMap_eq_span_map_of_pivotBasis _ F.Ibar Gb β hGbI hsp)
    (linearSubst_map_mem_span_residueFieldHom F hS h hON Gb β hsp G0' hpiv hdeg hR1 hρ q q0 hq hq0 hc0 hκ1 ht2 htB hc T₁ T₂ hT₁ hT₂
      ha hL τR hτ hτb htR Gt hGt hGtr)
    (linearSubst_map_mem_span_residueFieldHom F hS h hON Gb β hsp G0' hpiv hdeg hR1 hρ q q0 hq hq0 hc0 hκ1 ht2 htB hc T₂ T₁ hT₂ hT₁
      (fun n r l => (ha n r l).symm) (fun n => areLinkedOnGround_symm F (hL n)) τ'R hτ' hτb' htR Gt hGt hGtr)
  set τπ := τR.map π with hτπ
  have hτd : ∀ a, τπ a a ≠ 0 := fun a h0 => by
    have := hdiag1 a
    rw [show π (τR a a) = τπ a a from rfl, h0, norm_zero] at this
    exact zero_ne_one this
  set Δ : Matrix (Fin F.m) (Fin F.m) K := Matrix.diagonal fun a => τπ a a with hΔ
  set Δi : Matrix (Fin F.m) (Fin F.m) K := Matrix.diagonal fun a => (τπ a a)⁻¹ with hΔi
  have hΔinv : Δ⁻¹ = Δi := Matrix.inv_eq_right_inv (by
    rw [hΔ, hΔi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext a; exact mul_inv_cancel₀ (hτd a))
  set N := τπ * Δi with hN
  have hNal : ∀ a l, N a l = τπ a l * (τπ l l)⁻¹ := fun a l => Matrix.mul_diagonal _ _ a l
  have hUT : IsLowerUnitriangular N := ⟨fun a => by rw [hNal, mul_inv_cancel₀ (hτd a)], fun a l hal => by
    rw [hNal, show τπ a l = π (τR a l) from rfl, hTauEqZeroOfLt a l hal, map_zero, zero_mul]⟩
  have hmap : (spanMap (residueFieldHom hc T₁ hT₁) F.Ibar).map (linearSubst N).toLinearMap =
      (spanMap (residueFieldHom hc T₂ hT₂) F.Ibar).map (linearSubst Δ⁻¹).toLinearMap := by
    have hcomp : (linearSubst Δ⁻¹).toLinearMap.comp (linearSubst τπ).toLinearMap = (linearSubst N).toLinearMap :=
      LinearMap.ext fun P => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
          AlgHom.toLinearMap_apply, linearSubst_linearSubst, hΔinv]
    rw [← e12, ← Submodule.map_comp, hcomp]
  intro a l
  have hNb := hUnitriangularNormLeOne (Desingularization.NonarchimedeanAnalysis.NormResidueField E) F.j F.m _ F.Ibar hPB hBdd hW K hroots (residueFieldHom hc T₁ hT₁) (residueFieldHom hc T₂ hT₂) e
    (fun s => π (b₁R s)) hnorm hopb0 N Δ hUT (fun a l hal => by rw [hΔ]; exact Matrix.diagonal_apply_ne _ hal)
    (fun a => by rw [hΔ, Matrix.diagonal_apply_eq]; exact hdiag1 a) hmap a l
  have hfac : τπ a l = N a l * τπ l l := by rw [hNal, mul_assoc, inv_mul_cancel₀ (hτd l), mul_one]
  show ‖τπ a l‖ ≤ 1
  rw [hfac, norm_mul, show ‖τπ l l‖ = 1 from hdiag1 l, mul_one]; exact hNb

end
end ResidualIndependence.PivotBasisDehomogenization
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end

section
open scoped NNReal Topology
open Filter


namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.AdditivePolynomials.PivotBasis

namespace ResidualIndependence.PivotBasisDehomogenization

section
variable {p : ℕ} [Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] [CharP E p] {κ : Type u}
  [Field κ] (F : FrobeniusFiniteFrame p E κ)

theorem false_of_isFrameDistLE_of_not_isFrameDistLE (hC : RescaledUltralimitExists.{u}) (hUnitriangularNormLeOne : UnitriangularNormLeOneOfDiagonalTwist.{u} p) (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) (h : F.ReducedIdealEqWithUnit)
    (hON : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T : E →+* H),
      (∀ y, ‖T y‖ = ‖y‖) → F.PreservesOrthonormalWithUnit T) (hW : IsWound F.Ibar)
    {d : ℕ} (Gb : Fin d → MvPolynomial (Fin F.m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) (β : Fin d → Fin F.m →₀ ℕ)
    (hGbI : ∀ s, Gb s ∈ F.Ibar) (hsp : ∀ Q ∈ F.Ibar, Q = ∑ s, MvPolynomial.coeff (β s) Q • Gb s)
    (G0' : Fin d → MvPolynomial (Fin F.m) E)
    (hpiv : ∀ s s', MvPolynomial.coeff (β s') (G0' s) = if s = s' then 1 else 0)
    (hdeg : ∀ s, (G0' s).totalDegree ≤ F.dg)
    (hred : ∀ s, Desingularization.NonarchimedeanAnalysis.IsReduction (G0' s : MvPowerSeries (Fin F.m) E) (Gb s))
    {R : ℝ} (hR1 : 1 < R) (hρ : F.ρ * R < 1)
    (q : Fin d → Fin F.nf → MvPowerSeries (Fin F.m) E) (q0 : Fin d → MvPowerSeries (Fin F.m) E)
    (hq : ∀ s i, IsRestrictedRadius R (q s i)) (hq0 : ∀ s, IsRestrictedRadius R (q0 s)) {β₀ c : ℝ} (hβ₀ : 0 < β₀) (hc0 : 0 ≤ c)
    (hc1 : c < 1)
    (ht2 : ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ ≤
      max (Real.exp (-β₀)) c)
    (htB : ∀ r, 1 ≤ r → r ≤ R → ∀ s I, ‖MvPowerSeries.coeff I (idealCombination F q q0 s - (G0' s : MvPowerSeries (Fin F.m) E))‖ *
      r ^ I.degree ≤ max (Real.exp (-β₀)) (c * r ^ F.dg))
    {e : ℕ} (H : ℕ → Type u) [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
    (T₁ T₂ : ∀ n, E →+* H n) (b₁ b₂ : ∀ n, Fin e → H n) (μ : ℕ → ℝ)
    (hiso : ∀ n x, ‖T₁ n x‖ = ‖x‖ ∧ ‖T₂ n x‖ = ‖x‖)
    (ha : ∀ n r l, T₁ n (F.a r l) = T₂ n (F.a r l)) (hL : ∀ n, F.AreLinkedOnGround (T₁ n) (T₂ n)) (hμ : ∀ n, 0 ≤ μ n)
    (ha₁ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ n (F.u s)) (b₁ n)) (Real.exp (μ n)))
    (ha₂ : ∀ n, IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ n (F.u s)) (b₂ n)) (Real.exp (μ n)))
    (hwin : ∀ n : ℕ, IsFrameDistLE (F.M.map (T₁ n)) (F.M.map (T₂ n)) (Real.exp (Real.log R / ((n : ℝ) + 1))))
    (hnw : ∀ n : ℕ, ¬ IsFrameDistLE (F.M.map (T₁ n)) (F.M.map (T₂ n)) (Real.exp (((n : ℝ) + 1) * μ n))) :
    False := by
  classical
  have hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖ := fun n x => (hiso n x).1
  have hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖ := fun n x => (hiso n x).2
  have hκ1 : max (Real.exp (-β₀)) c < 1 := max_lt ((Real.exp_lt_exp.2 (by linarith : -β₀ < 0)).trans_eq Real.exp_zero) hc1
  set tst := Real.log R with htst
  have htst0 : 0 < tst := Real.log_pos hR1
  have hexpt : Real.exp tst = R := Real.exp_log (by linarith)
  set τ : ∀ n, Matrix (Fin F.m) (Fin F.m) (H n) := fun n => F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹
  set τ' : ∀ n, Matrix (Fin F.m) (Fin F.m) (H n) := fun n => F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹
  have hne0 : ∃ a l, ¬ (‖τ 0 a l‖ ≤ Real.exp ((((0 : ℕ) : ℝ) + 1) * μ 0) ∧
      ‖τ' 0 a l‖ ≤ Real.exp ((((0 : ℕ) : ℝ) + 1) * μ 0)) := by
    have := hnw 0; unfold IsFrameDistLE at this; push Not at this ⊢
    exact this
  obtain ⟨a0, _, _⟩ := hne0
  have : Nonempty (Fin F.m) := ⟨a0⟩
  have hne : (Finset.univ : Finset (Fin F.m × Fin F.m × Bool)).Nonempty := Finset.univ_nonempty
  let g : ∀ n, Fin F.m × Fin F.m × Bool → ℝ := fun n i =>
    if i.2.2 then ‖τ n i.1 i.2.1‖ else ‖τ' n i.1 i.2.1‖
  let D : ℕ → ℝ := fun n => Finset.univ.sup' hne (g n)
  have hgD : ∀ n i, g n i ≤ D n := fun n i => Finset.le_sup' (g n) (Finset.mem_univ i)
  have hDg : ∀ n, ∃ i, D n = g n i := fun n => by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (g n); exact ⟨i, hi⟩
  have hDwin : ∀ n : ℕ, D n ≤ Real.exp (tst / ((n : ℝ) + 1)) := fun n =>
    Finset.sup'_le hne _ fun i _ => by
      simp only [g]; split_ifs
      · exact (hwin n i.1 i.2.1).1
      · exact (hwin n i.1 i.2.1).2
  have hDnw : ∀ n : ℕ, Real.exp (((n : ℝ) + 1) * μ n) < D n := fun n => by
    have := hnw n; unfold IsFrameDistLE at this; push Not at this
    obtain ⟨a, l, h⟩ := this
    by_cases h1 : ‖τ n a l‖ ≤ Real.exp (((n : ℝ) + 1) * μ n)
    · exact lt_of_lt_of_le (h h1) (hgD n (a, l, false))
    · exact lt_of_lt_of_le (not_le.1 h1) (hgD n (a, l, true))
  have hDpos : ∀ n, 0 < D n := fun n => lt_trans (Real.exp_pos _) (hDnw n)
  set t : ℕ → ℝ := fun n => Real.log (D n) with ht
  have hexpt' : ∀ n, Real.exp (t n) = D n := fun n => Real.exp_log (hDpos n)
  have htμ : ∀ n : ℕ, ((n : ℝ) + 1) * μ n < t n := fun n =>
    (Real.lt_log_iff_exp_lt (hDpos n)).2 (hDnw n)
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hμ1 : ∀ n : ℕ, μ n ≤ ((n : ℝ) + 1) * μ n := fun n => by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    nlinarith [hμ n]
  have htpos : ∀ n, 0 < t n := fun n => lt_of_le_of_lt (by nlinarith [hμ n, hn1 n]) (htμ n)
  have htle : ∀ n : ℕ, t n ≤ tst / ((n : ℝ) + 1) := fun n =>
    (Real.log_le_iff_le_exp (hDpos n)).2 (hDwin n)
  have hμt : ∀ n, μ n ≤ t n := fun n => (hμ1 n).trans (htμ n).le
  have hμtle : ∀ n : ℕ, μ n / t n ≤ 1 / ((n : ℝ) + 1) := fun n => by
    rw [div_le_div_iff₀ (htpos n) (hn1 n)]
    nlinarith [htμ n]
  have ht0' := tendsto_hyperfilter_zero_of_le_inv_succ (f := fun n => t n / tst) (fun n => div_nonneg (htpos n).le htst0.le)
    (fun n => by rw [div_le_iff₀ htst0]; rw [div_mul_eq_mul_div, one_mul]; exact htle n)
  have ht0 : Tendsto t (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    have := ht0'.const_mul tst
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have hμl := tendsto_hyperfilter_zero_of_le_inv_succ (fun n => div_nonneg (hμ n) (htpos n).le) hμtle
  have htR : ∀ n, Real.exp (t n) ≤ R := fun n => by
    rw [← hexpt]; refine Real.exp_le_exp.2 ((htle n).trans ?_)
    exact div_le_self htst0.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  obtain ⟨K, _, _, Rg, π, hsurj, hmem, hlim⟩ := hC H t (Filter.hyperfilter ℕ) htpos
  have hc : ScaledUltralimitData H t (Filter.hyperfilter ℕ) K Rg π := ⟨hmem, hlim, htpos, ht0, hsurj⟩
  have hbτ : ∀ a l n, ‖τ n a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul, hexpt']; exact hgD n (a, l, true)
  have hbτ' : ∀ a l n, ‖τ' n a l‖ ≤ Real.exp (1 * t n) := fun a l n => by
    rw [one_mul, hexpt']; exact hgD n (a, l, false)
  let τR : Matrix (Fin F.m) (Fin F.m) Rg := fun a l => ofBound hc (fun n => τ n a l) 1 (hbτ a l)
  let τ'R : Matrix (Fin F.m) (Fin F.m) Rg := fun a l => ofBound hc (fun n => τ' n a l) 1 (hbτ' a l)
  have hτ : ∀ n, τR.map (evalRingHom Rg n) = F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹ := fun n => by
    funext a l; rfl
  have hτ' : ∀ n, τ'R.map (evalRingHom Rg n) = F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹ := fun n => by
    funext a l; rfl
  have hτb : ∀ n a l, ‖(F.M.map (T₁ n) * (F.M.map (T₂ n))⁻¹) a l‖ ≤ Real.exp (t n) := fun n a l => by
    rw [hexpt']; exact hgD n (a, l, true)
  have hτb' : ∀ n a l, ‖(F.M.map (T₂ n) * (F.M.map (T₁ n))⁻¹) a l‖ ≤ Real.exp (t n) := fun n a l => by
    rw [hexpt']; exact hgD n (a, l, false)
  choose Gt hGt hGtr using fun s => exists_lift_of_isReduction (hred s)
  have side1 := norm_ultralimit_transitionMatrix_le_one F hUnitriangularNormLeOne hS h hON hW Gb β hGbI hsp G0' hpiv hdeg hR1.le hρ q q0 hq hq0 hc0 hκ1 ht2 htB
    Gt hGt hGtr hc T₁ T₂ b₁ μ hT₁ hT₂ ha hL hμt hμl ha₁ τR τ'R hτ hτ' hτb hτb' htR
  have side2 := norm_ultralimit_transitionMatrix_le_one F hUnitriangularNormLeOne hS h hON hW Gb β hGbI hsp G0' hpiv hdeg hR1.le hρ q q0 hq hq0 hc0 hκ1 ht2 htB
    Gt hGt hGtr hc T₂ T₁ b₂ μ hT₂ hT₁ (fun n r l => (ha n r l).symm) (fun n => areLinkedOnGround_symm F (hL n))
    hμt hμl ha₂ τ'R τR hτ' hτ hτb' hτb htR
  obtain ⟨⟨a, l, bb⟩, hS'⟩ := exists_setOf_mem_ultrafilter_of_finite (Filter.hyperfilter ℕ) (fun n i => D n = g n i) hDg
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero; linarith
  cases bb with
  | true =>
    have := norm_proj_eq_exp_one_of_eventually_norm_eq_exp hc (τR a l) (Filter.mem_of_superset hS' fun n hn => by
      show ‖τ n a l‖ = Real.exp (t n)
      rw [hexpt']; exact hn.symm)
    have := side1 a l
    linarith
  | false =>
    have := norm_proj_eq_exp_one_of_eventually_norm_eq_exp hc (τ'R a l) (Filter.mem_of_superset hS' fun n hn => by
      show ‖τ' n a l‖ = Real.exp (t n)
      rw [hexpt']; exact hn.symm)
    have := side2 a l
    linarith

end
end ResidualIndependence.PivotBasisDehomogenization

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.PivotBasisDehomogenization in
theorem movingWindowOfIsWoundCompleteTargets_of_rescaledUltralimitExists {p : ℕ} (hC : RescaledUltralimitExists.{u}) (hUnitriangularNormLeOne : ∀ [Fact p.Prime], UnitriangularNormLeOneOfDiagonalTwist.{u} p) (hL : ExistsLiftOfRelationsXZeroEqOne.{u} p)
    (hS : ResidueNormSubstEqZeroXZeroEqOne.{u} p) : MovingWindowOfIsWoundCompleteTargets.{u} p := by
  intro E _ _ _ κ _ F h hON hW e
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero E p with hp | hp
    · exact hp
    · exfalso
      subst hp
      obtain ⟨a0, h0⟩ := F.opb.1 0
      obtain ⟨a1, h1⟩ := F.opb.1 1
      simp only [pow_zero, mul_one] at h0 h1
      rw [← h1] at h0
      exact zero_ne_one h0
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, Gb, β, G0', R, q, q0, β₀, c, hGbI, hsp, hpiv, hdeg, hint, hred, hR1, hρ, hq, hq0, hβ₀, hc0, hc1,
    ht2, htB⟩ := exists_pivotBasis_and_restricted_lifts F hL h
  by_contra hno
  have key : ∀ n : ℕ, ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H)
      (T₁ T₂ : E →+* H) (b₁ b₂ : Fin e → H) (μ : ℝ),
      (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) ∧ (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) ∧ F.AreLinkedOnGround T₁ T₂ ∧
      0 ≤ μ ∧ IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) ∧
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) ∧
      IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (Real.log R / ((n : ℝ) + 1))) ∧
      ¬ IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (((n : ℝ) + 1) * μ)) := by
    intro n
    by_contra hn
    apply hno
    refine ⟨(n : ℝ) + 1, Real.log R / ((n : ℝ) + 1), by positivity,
      div_pos (Real.log_pos hR1) (by positivity), ?_⟩
    intro H _ _ T₁ T₂ b₁ b₂ μ hiso ha hLk hμ ha1 ha2 hw
    by_contra hnw
    exact hn ⟨H, inferInstance, inferInstance, T₁, T₂, b₁, b₂, μ, hiso, ha, hLk, hμ, ha1, ha2, hw, hnw⟩
  choose H i1 i2 T₁ T₂ b₁ b₂ μ hpr using key
  exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidualIndependence.PivotBasisDehomogenization.false_of_isFrameDistLE_of_not_isFrameDistLE F hC hUnitriangularNormLeOne hS h hON hW Gb β hGbI hsp G0' hpiv hdeg hred hR1 hρ q q0 hq hq0 hβ₀ hc0 hc1
    ht2 htB H T₁ T₂ b₁ b₂ μ (fun n => (hpr n).1) (fun n => (hpr n).2.1) (fun n => (hpr n).2.2.1)
    (fun n => (hpr n).2.2.2.1) (fun n => (hpr n).2.2.2.2.1) (fun n => (hpr n).2.2.2.2.2.1)
    (fun n => (hpr n).2.2.2.2.2.2.1) (fun n => (hpr n).2.2.2.2.2.2.2)

theorem windowOfIsWoundCompleteTargets_of_movingWindow {p : ℕ} (h : MovingWindowOfIsWoundCompleteTargets.{u} p) : WindowOfIsWoundCompleteTargets.{u} p := by
  intro E _ _ _ κ _ F hI hON hW e
  obtain ⟨C₀, t₀, hC₀, ht₀, hw⟩ := h E κ F hI hON hW e
  exact ⟨C₀, t₀, hC₀, ht₀, fun H _ _ T₁ T₂ b₁ b₂ μ hiso _ ha hL hμ h1 h2 hwin =>
    hw H T₁ T₂ b₁ b₂ μ hiso ha hL hμ h1 h2 hwin⟩

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
end
