import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.NormalizedBlowupTransfer
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.LevelInvariants
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceChartFormula
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squareNorm_mem_of_iteratedInversionInvariant {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    {τ : Fin r → K} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG)
    {c : K} {m : Fin r → ℤ} (hc : c ≠ 0) (hm : AddMonoidAlgebra.single m c ∈ R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ R := by
  classical
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmw : ∀ D ∉ Dset, m D = 0 := fun D hD => hw _ hm m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single m c) (single_ne_zero.2 hc) D hD
  have hτ' : ∀ D', (fun D => if D ∈ Dset then τ D else 1) D' ≠ 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · simp only [if_pos hD']; exact (hu D' hD').1
    · simp only [if_neg hD']; exact one_ne_zero
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ' R (· ∈ Dset) (fun D hD => by
    simp only [if_pos hD]; exact ⟨(hu D hD).2.1, (hu D hD).2.2.1⟩) m hmw
  have he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => if D ∈ Dset then τ D else 1) m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ m hmw]
  rw [he] at ht
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist]
  exact R.mul_mem (R.pow_mem hm 2) ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.eq_single_zero_of_isHomogeneousOfDegree_zero {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f 0) : f = single 0 (f.coeff 0) := by
  ext m
  rw [coeff_single]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    by_contra hne
    exact hm (hf (Finsupp.mem_support_iff.mpr hne))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_degreeZeroPart {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hN : IsNoetherianRing R) :
    IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) := by
  have hπ : ∀ x : R, (single 0 ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R := fun x =>
    Algebra.mem_inf.mpr ⟨hR x x.2 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  let ι0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R →ₐ[k] R := Subalgebra.inclusion inf_le_left
  let π0 : R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R := fun x => ⟨_, hπ x⟩
  have hπι : ∀ a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R, π0 (ι0 a) = a := by
    intro a
    apply Subtype.ext
    exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.eq_single_zero_of_isHomogeneousOfDegree_zero (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants (Algebra.mem_inf.mp a.2).2)).symm
  have hadd : ∀ x y : R, π0 (x + y) = π0 x + π0 y := by
    intro x y; apply Subtype.ext
    show single 0 (((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) + y).coeff 0) = single 0 ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0) + single 0 ((y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0)
    rw [coeff_add, Finsupp.add_apply, single_add]
  have hmul : ∀ (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) (x : R), π0 (ι0 a * x) = a * π0 x := by
    intro a x; apply Subtype.ext
    have ha := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.eq_single_zero_of_isHomogeneousOfDegree_zero (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants (Algebra.mem_inf.mp a.2).2)
    show single 0 (((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * x).coeff 0) = (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single 0 ((x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0)
    rw [ha, coeff_single_zero_mul, single_mul_single, add_zero]
  have hcm : ∀ I : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R), (I.map ι0).comap ι0 = I := by
    intro I
    refine le_antisymm (fun a ha => ?_) Ideal.le_comap_map
    rw [Ideal.mem_comap, Ideal.map] at ha
    have key : ∀ y ∈ Ideal.span ((ι0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R → R) '' I), ∀ b : R, π0 (b * y) ∈ I := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        refine hy.elim fun a' ha' => ?_
        intro b; rw [← ha'.2, mul_comm, hmul]; exact I.mul_mem_right _ ha'.1
      | zero => intro b; rw [mul_zero, show (0 : R) = ι0 0 from (map_zero _).symm, hπι]; exact I.zero_mem
      | add x y _ _ hx hy => intro b; rw [mul_add, hadd]; exact I.add_mem (hx b) (hy b)
      | smul c y _ hy => intro b; rw [smul_eq_mul, ← mul_assoc]; exact hy _
    have := key _ ha 1
    rwa [one_mul, hπι] at this
  rw [IsNoetherianRing, isNoetherian_iff'] at *
  have h : ∀ I J : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R), I.map ι0 ≤ J.map ι0 ↔ I ≤ J := by
    intro I J
    refine ⟨fun h => ?_, fun h => Ideal.map_mono h⟩
    rw [← hcm I, ← hcm J]; exact Ideal.comap_mono h
  exact (OrderEmbedding.ofMapLEIff (fun I : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) => I.map ι0) h).wellFoundedGT

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

section

variable {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
  {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.degreeZeroPart_eq_of_nodeInvariant (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) :
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (N.constants : Set (FractionRing A))) :=
  h.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators := h.2.2.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pi_of_nodeInvariant (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) :
    ∃ π₀ : N.constants, AddMonoidAlgebra.single 0 (π₀ : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients N.piCoefficient N.piExponent ∧
      ∀ (Q : Ideal N.constants) [Q.IsPrime], (Sj.map (algebraMap A N.constants) ≤ Q ↔ π₀ ∈ Q) := h.2.2.2.2.2.1

end

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r (single 0 x) = x := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single 0 x

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_chart_of_graded {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)} (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hN : IsNoetherianRing R)
    (hZ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set (FractionRing A))) :
    IsNoetherianRing C := by
  have := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_degreeZeroPart hR hN
  have hm : ∀ x : C, (single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R := by
    intro x
    have : (single 0 (x : FractionRing A) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by
      rw [hZ]; exact ⟨x, x.2, rfl⟩
    exact this
  let f : C →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R :=
    { toFun := fun x => ⟨_, hm x⟩
      map_one' := Subtype.ext (by simp [AddMonoidAlgebra.one_def])
      map_mul' := fun x y => Subtype.ext (by simp [single_mul_single])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp [single_add]) }
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := congrArg (fun z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) hxy
    simp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero] at h1
    exact Subtype.ext h1
  have hsurj : Function.Surjective f := by
    intro a
    have ha : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := a.2
    rw [hZ] at ha
    refine ha.elim fun c hc => ⟨⟨c, hc.1⟩, Subtype.ext hc.2⟩
  exact isNoetherianRing_of_ringEquiv (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) (RingEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_single_mem_span_squareNorm {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)}
    (hZ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set (FractionRing A)))
    {τ : Fin r → FractionRing A} {F : List (FractionRing A × (Fin r → ℤ))} {x : FractionRing A}
    (h : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F})) :
    x ∈ Submodule.span C {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F} := by
  have key : ∀ y ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ F}),
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r y ∈ Submodule.span C {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      refine hy.elim fun p hp => ?_
      rw [← hp.2]
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero]
      exact Submodule.subset_span (List.mem_map.2 ⟨p, hp.1, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a y _ hy =>
      have ha : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := a.2
      rw [hZ] at ha
      refine ha.elim fun c hc => ?_
      have hca : (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) = single 0 c := hc.2.symm
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hca, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero]
      have : (⟨c, hc.1⟩ : C) • _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r y ∈ Submodule.span C {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList τ F} :=
        Submodule.smul_mem _ _ hy
      exact this
  have := key _ h
  rwa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero] at this

section

variable {Sj IW pw : Ideal A} {CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C}
  {Dom : Subalgebra A (FractionRing A) → Prop} {cidx : Fin r ↪ ℕ} {Dset : Finset (Fin r)} {N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squaredNorms_ne_nil_and_mem (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) {D : Fin r} {F : List (FractionRing A × (Fin r → ℤ))}
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F ≠ [] ∧ ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F, g ∈ N.constants ∧ g ∈ nonZeroDivisors (FractionRing A) := by
  have hI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant hN
  refine ⟨by simpa [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList] using hF.1, fun g hg => ?_⟩
  refine (List.mem_map.1 hg).elim fun p hp => ?_
  have hp' := hF.2.1 p hp.1
  refine hp'.2.elim fun hR _ => ?_
  have hs := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squareNorm_mem_of_iteratedInversionInvariant hI hp'.1 hR
  have hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm N.weightTwoCoefficients p.1 p.2 ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) :=
    Algebra.mem_inf.mpr ⟨hs, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.degreeZeroPart_eq_of_nodeInvariant hN] at hz
  refine hz.elim fun c hc => ?_
  have hcg : c = g := by
    have h1 := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) hc.2
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm at h1
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.augmentation_single_zero] at h1
    rw [h1, ← hp.2]
  refine ⟨hcg ▸ hc.1, mem_nonZeroDivisors_of_ne_zero ?_⟩
  rw [← hp.2]
  refine mul_ne_zero (pow_ne_zero _ hp'.1) (Finset.prod_ne_zero_iff.mpr fun D _ => ?_)
  by_cases hD : D ∈ Dset
  · exact zpow_ne_zero _ (hI.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD).1
  · rw [hI.2.2.2.2.2.2.2.2.2.2.1 _ hR p.2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single p.2 p.1) (single_ne_zero.2 hp'.1) D hD]
    simp

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squareNorm_pow {τ : Fin r → FractionRing A} {c π₀ : FractionRing A} {m : Fin r → ℤ}
    (h : AddMonoidAlgebra.single 0 π₀ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m) (M : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c ^ M) (M • m) = AddMonoidAlgebra.single 0 (π₀ ^ M) := by
  have h' := congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation (FractionRing A) r) h
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm at h' ⊢
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroTransfer.augmentation_single] at h'
  rw [h', mul_pow, ← pow_mul, ← Finset.prod_pow]
  congr 2
  · ring
  · refine Finset.prod_congr rfl fun D _ => ?_
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    simp only [Pi.smul_apply, nsmul_eq_mul]
    ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pow_mem_span_squaredNorms (hCo : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal.{u}) (hN : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N) {D : Fin r} (hD : D ∈ Dset)
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) :
    ∃ e : ℕ, ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈ Submodule.span N.constants {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} := by
  have hZ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.degreeZeroPart_eq_of_nodeInvariant hN
  have hI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.iteratedInversionInvariant_of_nodeInvariant hN
  refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.exists_pi_of_nodeInvariant hN).elim fun π₀ hπ₀ => ?_
  have hco := hCo k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI
  refine hco.elim fun M hM => hM.elim fun hMR hMt => ?_
  have e1 : (AddMonoidAlgebra.single N.piExponent N.piCoefficient ^ M : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) =
      AddMonoidAlgebra.single (M • N.piExponent) (N.piCoefficient ^ M) := AddMonoidAlgebra.single_pow _ _ _
  have hR' : AddMonoidAlgebra.single (M • N.piExponent) (N.piCoefficient ^ M) ∈ N.chart := e1 ▸ hMR
  have hsq := hF.2.2.2 (N.piCoefficient ^ M) (M • N.piExponent) hR' (by
      have : (⟨_, hR'⟩ : N.chart) = ⟨_, hMR⟩ := Subtype.ext e1.symm
      rw [this]; exact hMt)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.squareNorm_pow hπ₀.1 M] at hsq
  have h1 : (π₀ : FractionRing A) ^ M ∈ Submodule.span N.constants {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F} := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_single_mem_span_squareNorm hZ hsq
  have : IsNoetherianRing N.constants := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.isNoetherianRing_chart_of_graded hI.1 hI.2.1 hZ
  have hrad : Sj.map (algebraMap A N.constants) ≤ (Ideal.span {π₀}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q hQ => ?_
    have := hQ.2
    exact (hπ₀.2 Q).2 (hQ.1 (Ideal.mem_span_singleton_self π₀))
  refine (Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)).elim fun L hL => ?_
  refine ⟨L * M, fun a ha => ?_⟩
  let J : Ideal N.constants :=
    Submodule.comap (Algebra.linearMap N.constants (FractionRing A)) (Submodule.span N.constants {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F})
  have hJ : Ideal.span {π₀ ^ M} ≤ J := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show ((π₀ ^ M : N.constants) : FractionRing A) ∈ Submodule.span N.constants {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F}
    rw [SubmonoidClass.coe_pow]; exact h1
  have h2 : algebraMap A N.constants a ∈ (Sj.map (algebraMap A N.constants)) ^ (L * M) := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
  rw [pow_mul] at h2
  have h3 : (Sj.map (algebraMap A N.constants) ^ L) ^ M ≤ Ideal.span {π₀ ^ M} := by
    rw [← Ideal.span_singleton_pow]; exact Ideal.pow_right_mono hL M
  exact hJ (h3 h2)

end

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
