import Foliation.AllRanks.Global.Stages.StageDerivations
import Foliation.AllRanks.Global.Stages.RankOfPresentation
import Foliation.AllRanks.Global.Stages.TangentFromStageAction
import Foliation.AllRanks.Global.Stages.PrimesOverVarietyCharts
import Foliation.AllRanks.Global.Stages.TangentChartCombinationProved
import Foliation.AllRanks.Global.Stages.DerivationsAlongEtaleMaps
import Foliation.AllRanks.Global.Stages.CoarseIdealStep
import Foliation.AllRanks.Global.Stages.NextChartFractionsAtPrimeFrame

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Resolution Curves.GlobalStep Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem spanIn_subset_of_le {R L : Subalgebra k E} (h : R ≤ L) {S : Set E} : spanIn R S ⊆ spanIn L S := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  show x ∈ Submodule.span L S
  clear hx
  induction hx' using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span hs
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have h2 := Submodule.smul_mem (Submodule.span L S) (⟨(c : E), h c.2⟩ : L) ha
    rw [Subalgebra.smul_def] at h2 ⊢
    exact h2

theorem spanIn_subset_of_subset_spanIn {L : Subalgebra k E} {S T : Set E} (h : S ⊆ spanIn L T) : spanIn L S ⊆ spanIn L T :=
  fun x hx => (Submodule.span_le.2 h) hx

theorem spanIn_mono_set {L : Subalgebra k E} {S T : Set E} (h : S ⊆ T) : spanIn L S ⊆ spanIn L T :=
  fun x hx => (Submodule.span_mono h) hx

theorem derivation_mapsTo_spanIn (L : Subalgebra k E) (S : Set E) (θ : Derivation k E E) (hL : ∀ c ∈ L, θ c ∈ L)
    (hS : ∀ s ∈ S, θ s ∈ spanIn L S) : ∀ x ∈ spanIn L S, θ x ∈ spanIn L S := by
  intro x hx
  show θ x ∈ Submodule.span L S
  have hx' : x ∈ Submodule.span L S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · have h2 := Submodule.smul_mem (Submodule.span L S) c ha
      rwa [Subalgebra.smul_def] at h2
    · have h2 := Submodule.smul_mem (Submodule.span L S) (⟨θ c, hL c c.2⟩ : L)
        (show a ∈ Submodule.span L S from ‹_›)
      rw [Subalgebra.smul_def] at h2
      rw [mul_comm]; exact h2

theorem derivation_mapsTo_idealOnChart_of_le [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (A C : Subalgebra k E) (hAC : A ≤ C)
    (hAX : ∀ q : Ideal A, q.IsPrime → ∃ R ∈ X, LiesOverPoint K A q R)
    (t : Derivation k E E) (htC : ∀ c ∈ C, t c ∈ C)
    (htA : ∀ f ∈ idealOnChart K X π A, t f ∈ spanIn C (idealOnChart K X π A)) :
    ∀ x ∈ idealOnChart K X π C, t x ∈ idealOnChart K X π C := by
  intro x hx
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨htC x hx.1, fun Q' hQ' => ?_⟩
  have hqA : (Q'.comap (Subalgebra.inclusion hAC)).IsPrime := Ideal.IsPrime.comap _
  have hdom := dominates_locE_comap hAC Q' hQ'
  have hAL : locE A (Q'.comap (Subalgebra.inclusion hAC)) ≤ locE C Q' := hdom.1
  have hCL : C ≤ locE C Q' := Presentation.le_locE C Q'
  have h1 : (fun f : K => (f : E)) '' {f | ∃ R ∈ X, LiesOverPoint K C Q' R ∧ f ∈ π R} ⊆
      spanIn (locE C Q') (idealOnChart K X π A) := by
    rintro _ ⟨f, ⟨R, hRX, hlo, hf⟩, rfl⟩
    obtain ⟨R', hR'X, hlo'⟩ := hAX _ hqA
    have hlo'C : LiesOverPoint K C Q' R' := ⟨hlo'.1.trans hdom.1, hlo'.2.trans hdom.2⟩
    have hRR : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ' hR'X hRX hlo'C hlo
    subst hRR
    have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ A hAX _ hqA
      R' hR'X hlo'
    exact spanIn_subset_of_le hAL (hqc ⟨f, hf, rfl⟩)
  have h2 : idealOnChart K X π A ⊆ spanIn (locE C Q')
      ((fun f : K => (f : E)) '' {f | ∃ R ∈ X, LiesOverPoint K C Q' R ∧ f ∈ π R}) := by
    intro p hp
    have hp' := hp.2 _ hqA
    refine spanIn_mono_set ?_ (spanIn_subset_of_le hAL hp')
    rintro _ ⟨f, ⟨R, hRX, hlo, hf⟩, rfl⟩
    exact ⟨f, ⟨R, hRX, ⟨hlo.1.trans hdom.1, hlo.2.trans hdom.2⟩, hf⟩, rfl⟩
  have hxA : x ∈ spanIn (locE C Q') (idealOnChart K X π A) := spanIn_subset_of_subset_spanIn h1 (hx.2 Q' hQ')
  have htL : ∀ c ∈ locE C Q', t c ∈ locE C Q' := EtaleChartTransfer.derivation_mapsTo_locE hQ' t htC
  have hst := derivation_mapsTo_spanIn (locE C Q') (idealOnChart K X π A) t htL (fun s hs => spanIn_subset_of_le hCL (htA s hs)) x hxA
  exact spanIn_subset_of_subset_spanIn h2 hst

theorem stage_derivation_mapsTo_span {A B : Subalgebra k E} (hAB : A ≤ B) {ρ n : ℕ} (D0 : Fin (ρ + n) → IntDerivation (MvPolynomial (Fin n) A))
    (pi : Ideal A) (b : Fin n → B) (D : StageDatum E A n)
    (hS : letI := algebraOfLe hAB; D.IsStage D0 pi b B.val.toRingHom) (C : Subalgebra k E) (hπC : ∀ m, D.π m ∈ C)
    (η : Fin D.Δ.rank → D.M) (t : Derivation k E E) (ht : ∀ m, t (D.π m) = D.π (D.Δ.action η m)) :
    ∀ f ∈ Subtype.val '' (pi : Set A), t f ∈ spanIn C (Subtype.val '' (pi : Set A)) := by
  classical
  letI := algebraOfLe hAB
  have hcomp : ∀ f, D.π (D.σ0 f) = B.val.toRingHom (MvPolynomial.aeval b f) :=
    fun f => congrArg (fun φ => φ f) hS.2.2.2.2.2.1
  have hπC' : ∀ x : A, D.π (D.σ0 (MvPolynomial.C x)) = (x : E) := by
    intro x; rw [hcomp, MvPolynomial.aeval_C]; rfl
  have hlog := hS.2.2.2.2.1
  have hgen : ∀ y ∈ pi.map (D.σ0.comp MvPolynomial.C), D.π y ∈ spanIn C (Subtype.val '' (pi : Set A)) := by
    intro y hy
    have hy' : y ∈ Ideal.span ((D.σ0.comp MvPolynomial.C) '' (pi : Set A)) := hy
    show D.π y ∈ Submodule.span C _
    clear hy
    induction hy' using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨p, hp, rfl⟩ := hs
      rw [RingHom.comp_apply, hπC']
      exact Submodule.subset_span ⟨p, hp, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul m a _ ha =>
      rw [smul_eq_mul, map_mul]
      have h2 := Submodule.smul_mem (Submodule.span C (Subtype.val '' (pi : Set A))) (⟨D.π m, hπC m⟩ : C) ha
      rwa [Subalgebra.smul_def] at h2
  rintro _ ⟨p, hp, rfl⟩
  rw [← hπC' p, ht]
  apply hgen
  unfold DerivationDatum.action
  refine Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
  exact hlog l _ (Ideal.mem_map_of_mem _ hp)

theorem exists_free_le_tsharp_of_linearIndependent [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (C : Subalgebra k E)
    (hKC : K ≤ InvariantIdeals.fractionFieldIn C) {f : ℕ} (t : Fin f → Derivation k E E) (htF : ∀ j, t j ∈ Statement.RationalCharts.extendedFoliation K F)
    (htC : ∀ j, ∀ c ∈ C, t j c ∈ C) (hind : LinearIndependent E t)
    (hlog : ∀ j, ∀ x ∈ idealOnChart K X π C, t j x ∈ idealOnChart K X π C) :
    ∃ T₁ : Submodule C (Derivation k C C), T₁ ≤ InvariantIdeals.foliationLogDerivations K F C (idealOnChart K X π C) ∧ Module.Free C T₁ ∧
      Module.Finite C T₁ ∧ Module.finrank C T₁ = f ∧ ∀ j, t j ∈ InvariantIdeals.derivationExtensions K F C T₁ := by
  classical
  let r : Fin f → Derivation k C C := fun j => InvariantIdeals.restrictDerivationSubalgebra C (t j) (htC j)
  have hr : ∀ j (c : C), ((r j c : C) : E) = t j c := fun _ _ => rfl
  have hli : LinearIndependent C r := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∑ j, ((g j : C) : E) • t j = 0 := by
      refine InvariantIdeals.derivation_ext_of_agree_on_chart K hK C hKC _ _ (fun c hc => ?_)
      have h1 := congrArg (fun V : Derivation k C C => ((V ⟨c, hc⟩ : C) : E)) hg
      simp only [derivation_finsetSum_apply_subalgebra, Derivation.smul_apply, smul_eq_mul, AddSubmonoidClass.coe_finsetSum,
        MulMemClass.coe_mul, Derivation.zero_apply, ZeroMemClass.coe_zero] at h1
      rw [InvariantIdeals.derivation_finsetSum_apply, Derivation.zero_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [hr]
    have h2 := Fintype.linearIndependent_iff.1 hind _ h0
    intro j
    exact Subtype.ext (h2 j)
  let T₁ : Submodule C (Derivation k C C) := Submodule.span C (Set.range r)
  let bas : Module.Basis (Fin f) C T₁ := Module.Basis.span hli
  refine ⟨T₁, ?_, Module.Free.of_basis bas, Module.Finite.of_basis bas, ?_, fun j => ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    refine (mem_foliationLogDerivations_iff K F C _ (r j)).2 ⟨⟨t j, htF j, fun s => rfl⟩, fun x hx => ?_⟩
    rw [hr]
    exact (mem_spanIn_idealOnChart_iff K X π C _).2 (hlog j x ((mem_spanIn_idealOnChart_iff K X π C x).1 hx))
  · rw [Module.finrank_eq_card_basis bas, Fintype.card_fin]
  · exact ⟨htF j, r j, Submodule.subset_span ⟨j, rfl⟩, fun c => rfl⟩

theorem mem_span_stage_derivations [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) {A : Type u} [CommRing A] {n : ℕ} (D : StageDatum E A n)
    (hR : ∀ f ∈ D.Δ.ideal, D.π f = 0) (hKD : K ≤ InvariantIdeals.fractionFieldIn (Algebra.adjoin k (Set.range D.π)))
    (x : Fin n → D.M) (hxR : ∀ i, x i ∈ D.Δ.ideal) (Y : Fin n → Fin D.Δ.rank → D.M)
    (η : Fin (Module.finrank K F) → Fin D.Δ.rank → D.M) (t : Fin (Module.finrank K F) → Derivation k E E)
    (U : D.M) (hU0 : D.π U ≠ 0) (ht : ∀ j m, t j (D.π m) = D.π (D.Δ.action (η j) m))
    (hdec : ∀ h : Fin D.Δ.rank → D.M, ∃ d : Fin (Module.finrank K F) → D.M, ∀ m,
      U ^ (1 + 1) * D.Δ.action h m = ∑ i, U ^ 1 * D.Δ.action h (x i) * D.Δ.action (Y i) m + ∑ j, d j * D.Δ.action (η j) m)
    (θ : Derivation k E E) (Th : Fin D.Δ.rank → D.M) (hTh : ∀ m, D.π (D.Δ.action Th m) = θ (D.π m))
    (hThR : ∀ g ∈ D.Δ.ideal, D.Δ.action Th g ∈ D.Δ.ideal) :
    θ ∈ Submodule.span E (Set.range t) := by
  classical
  obtain ⟨d, hd⟩ := hdec Th
  have hdl := map_act_eq_sum_of_decomposition K F D x Y η t U 1 hU0 ht Th 1 d hd
  let e : Fin (Module.finrank K F) → E := fun j => D.π (d j) * (D.π U)⁻¹ ^ (1 + 1)
  have hagree : ∀ m, θ (D.π m) = (∑ j, e j • t j) (D.π m) := by
    intro m
    rw [← hTh m, hdl m, InvariantIdeals.derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hR _ (hThR _ (hxR i)), zero_mul]), zero_add]
  have hθeq : θ = ∑ j, e j • t j :=
    InvariantIdeals.derivation_eq_of_eq_on_generators K hK (Algebra.adjoin k (Set.range D.π)) hKD D.π rfl θ _ hagree
  rw [hθeq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Foliation.AllRanks.Global.Stages
