import Desingularization.WeakFactorization.WeightedModels.Denominators
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

private theorem wdi_zero {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ LogRegularModels.spanIn R S :=
  (Submodule.span (↥R) S).zero_mem

private theorem wdi_add {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {x y : K}
    (hx : x ∈ LogRegularModels.spanIn R S) (hy : y ∈ LogRegularModels.spanIn R S) :
    x + y ∈ LogRegularModels.spanIn R S :=
  (Submodule.span (↥R) S).add_mem hx hy

private theorem wdi_smul {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R)
    (hx : x ∈ LogRegularModels.spanIn R S) : r * x ∈ LogRegularModels.spanIn R S := by
  have := (Submodule.span (↥R) S).smul_mem (⟨r, hr⟩ : R) hx
  simpa [Subalgebra.smul_def, LogRegularModels.spanIn] using this

private theorem wdi_subset_span {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} : S ⊆ LogRegularModels.spanIn R S :=
  Submodule.subset_span

private theorem wdi_span_span {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} :
    LogRegularModels.spanIn R (LogRegularModels.spanIn R S) = LogRegularModels.spanIn R S := by
  unfold LogRegularModels.spanIn
  rw [Submodule.span_eq]

private theorem wdi_span_le_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    LogRegularModels.spanIn R S ⊆ LogRegularModels.spanIn R' S := by
  intro x hx
  simp only [LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact wdi_subset_span hy
  | zero => exact wdi_zero
  | add y z _ _ hy hz => exact wdi_add hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def]
      exact wdi_smul (h a.2) hy

private theorem wdi_span_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) :
    LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  simp only [LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy =>
      rw [Subalgebra.smul_def]
      exact R.mul_mem a.2 hy

private theorem wdi_le_of_mem_spec {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K} (h : R ∈ LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem wdi_inv_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} {Q : Ideal A} (b : A) (hb : b ∉ Q) :
    (b : K)⁻¹ ∈ LogRegularModels.localizationAt A Q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

private theorem wdi_isUnitIn {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K} {Q : Ideal A} (b : A) (hb : b ∉ Q) :
    LogRegularModels.IsUnitIn (LogRegularModels.localizationAt A Q) (b : K) := by
  refine ⟨Algebra.subset_adjoin (Or.inl b.2), ?_, wdi_inv_mem b hb⟩
  intro h0
  apply hb
  have : b = 0 := Subtype.ext h0
  rw [this]
  exact Q.zero_mem

private theorem wdi_isUnitIn_one {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} : LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem wdi_chart {k K L : Type u} [Field k] [PerfectBaseField k] [Field K] [Algebra k K]
    [Field L] [Algebra k L] (hS : SubalgebraSpectrumProperties k)
    (F : GradedExtension k K L) {B : LogRegularModels.Model k L} (charts : Set (Subalgebra k L))
    (D : LogRegularModels.IdealSheaf k L)
    (hBeq : B = ⋃ A ∈ charts, LogRegularModels.spec A)
    (hlast : ∀ A ∈ charts, ∀ R ∈ B, F.degreeZero A ≤ F.degreeZero R → R ∈ LogRegularModels.spec A)
    {A : Subalgebra k L} (hA : A ∈ charts) {S : Set L} (hSA : S ⊆ A)
    (hgen : ∀ R' ∈ LogRegularModels.spec A, D R' = LogRegularModels.spanIn R' S)
    {R : Subalgebra k K} (hR : R ∈ LogRegularModels.spec (F.degreeZero A)) :
    wallDivisorIdeal F charts D R =
      LogRegularModels.spanIn R {x | F.embedding x ∈ LogRegularModels.radical A S} := by
  ext g
  constructor
  · rintro ⟨hgR, hg⟩
    obtain ⟨a, haA, s, hs0, hsR, hga⟩ :=
      localizedChart_eq_div F hR (embedding_mem_localizedChart F A hgR)
    have hsA : F.embedding s ∈ A := hs0
    have hsne : F.embedding s ≠ 0 := by
      intro h
      exact hsR.2.1 ((map_eq_zero_iff F.embedding (RingHom.injective F.embedding.toRingHom)).mp h)
    have haeq : a = F.embedding s * F.embedding g := by
      rw [hga, mul_div_cancel₀ a hsne]
    have key : ∃ s' ∈ F.degreeZero A, LogRegularModels.IsUnitIn R s' ∧
        ∃ n : ℕ, F.embedding s' * a ^ n ∈ LogRegularModels.spanIn A S := by
      by_contra hcon
      push Not at hcon
      let M : Submonoid A :=
        { carrier := {y | ∃ s' ∈ F.degreeZero A, LogRegularModels.IsUnitIn R s' ∧
              ∃ n : ℕ, (y : L) = F.embedding s' * a ^ n}
          one_mem' := ⟨1, (F.degreeZero A).one_mem, wdi_isUnitIn_one, 0, by simp⟩
          mul_mem' := by
            rintro y z ⟨s1, h1, u1, n1, e1⟩ ⟨s2, h2, u2, n2, e2⟩
            refine ⟨s1 * s2, (F.degreeZero A).mul_mem h1 h2, isUnitIn_mul_of_base u1 u2, n1 + n2, ?_⟩
            rw [MulMemClass.coe_mul, e1, e2, map_mul, pow_add]
            ring }
      let I : Ideal A := Ideal.span {y : A | (y : L) ∈ S}
      have hIspan : ∀ y ∈ I, (y : L) ∈ LogRegularModels.spanIn A S := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz => exact wdi_subset_span hz
        | zero => exact wdi_zero
        | add y z _ _ hy hz => rw [AddMemClass.coe_add]; exact wdi_add hy hz
        | smul c z _ hz => rw [smul_eq_mul, MulMemClass.coe_mul]; exact wdi_smul c.2 hz
      have hdisj : Disjoint (M : Set A) (I : Set A) := by
        rw [Set.disjoint_left]
        rintro y ⟨s', hs', hu, n, e⟩ hyI
        exact hcon s' hs' hu n (e ▸ hIspan y hyI)
      obtain ⟨Q, hQ, hIQ, hMQ⟩ := Ideal.exists_le_prime_disjoint I M hdisj.symm
      have notQ : ∀ y : A, y ∈ M → y ∉ Q := fun y hy hyQ => Set.disjoint_left.mp hMQ hyQ hy
      have hR' : LogRegularModels.localizationAt A Q ∈ LogRegularModels.spec A := ⟨Q, hQ, rfl⟩
      have hAR' := wdi_le_of_mem_spec hR'
      have hRR' : R ≤ F.degreeZero (LogRegularModels.localizationAt A Q) := by
        intro r hr
        obtain ⟨a', ha', s', hs', hsu, e⟩ :=
          localizedChart_eq_div F hR (embedding_mem_localizedChart F A hr)
        show F.embedding r ∈ LogRegularModels.localizationAt A Q
        rw [e, div_eq_mul_inv]
        exact Subalgebra.mul_mem _ (hAR' ha')
          (wdi_inv_mem ⟨F.embedding s', hs'⟩ (notQ _ ⟨s', hs', hsu, 0, by simp⟩))
      obtain ⟨-, n, hn⟩ := hg A hA hR _ hR' hRR'
      rw [hgen _ hR', wdi_span_span] at hn
      have han : a ^ n ∈ LogRegularModels.spanIn (LogRegularModels.localizationAt A Q) S := by
        rw [haeq, mul_pow]
        exact wdi_smul (Subalgebra.pow_mem _ (hAR' hsA) n) hn
      have hloc : IsLocalSubalgebra (LogRegularModels.localizationAt A Q) := (hS.spec_iff.mp hR').1
      have hSnon : S ⊆ LogRegularModels.nonUnits (LogRegularModels.localizationAt A Q) := by
        intro y hy
        refine ⟨hAR' (hSA hy), ?_⟩
        have hyI : (⟨y, hSA hy⟩ : A) ∈ I := Ideal.subset_span hy
        exact ClosureExtensionProperties.not_isU_locAt_of_mem hQ (hIQ hyI)
      have hnu : a ^ n ∈ LogRegularModels.nonUnits (LogRegularModels.localizationAt A Q) := by
        rw [← hS.nonU_add hloc]
        exact IdealSheaves.spanIn_mono hSnon han
      have hamem : (⟨a ^ n, A.pow_mem haA n⟩ : A) ∈ M :=
        ⟨1, (F.degreeZero A).one_mem, wdi_isUnitIn_one, n, by simp⟩
      exact hnu.2 (wdi_isUnitIn _ (notQ _ hamem))
    obtain ⟨s', hs', hsu', n, hn⟩ := key
    have hsA' : F.embedding s' ∈ A := hs'
    have hx0 : F.embedding (s' * s * g) ∈ LogRegularModels.radical A S := by
      have e : F.embedding (s' * s * g) = F.embedding s' * a := by
        rw [haeq, map_mul, map_mul, mul_assoc]
      rw [e]
      refine ⟨A.mul_mem hsA' haA, n + 1, ?_⟩
      have e2 : (F.embedding s' * a) ^ (n + 1) = (F.embedding s' ^ n * a) * (F.embedding s' * a ^ n) := by
        ring
      rw [e2]
      exact wdi_smul (A.mul_mem (A.pow_mem hsA' n) haA) hn
    have hu := isUnitIn_mul_of_base hsu' hsR
    have hgeq : g = (s' * s)⁻¹ * (s' * s * g) := by
      rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    rw [hgeq]
    exact wdi_smul hu.2.2 (wdi_subset_span (show s' * s * g ∈ {x | F.embedding x ∈ LogRegularModels.radical A S} from hx0))
  · intro hx
    have hJR : {x | F.embedding x ∈ LogRegularModels.radical A S} ⊆ (R : Set K) := by
      intro y hy
      exact wdi_le_of_mem_spec hR hy.1
    refine ⟨wdi_span_subset hJR hx, ?_⟩
    intro A'' hA'' _ R' hR' hRR'
    have hR'B : R' ∈ B := by
      rw [hBeq]
      exact Set.mem_biUnion hA'' hR'
    have hR'A : R' ∈ LogRegularModels.spec A :=
      hlast A hA R' hR'B (le_trans (wdi_le_of_mem_spec hR) hRR')
    have hAR' := wdi_le_of_mem_spec hR'A
    rw [hgen R' hR'A]
    have hemb : ∀ r ∈ R, F.embedding r ∈ R' := fun r hr => hRR' hr
    have h1 := embedding_mem_spanIn F hemb hx
    refine spanIn_subset_radical (wdi_span_subset (fun y hy => hAR' (hSA hy))) ?_ h1
    rintro _ ⟨y, ⟨hyA, m, hm⟩, rfl⟩
    exact ⟨hAR' hyA, m, wdi_subset_span (wdi_span_le_of_le hAR' hm)⟩

theorem wall_divisor_ideal_is_ideal : WallDivisorIdealIsIdeal.{u} := by
  unfold WallDivisorIdealIsIdeal
  intro k K L _ _ _ _ _ _ F B W charts D hcov _ _ hD hinv hwt
  have : PerfectBaseField k := PerfectBaseField.of_perfectField k
  have hS := subalgebraSpectrumProperties k
  have hG := gradingProperties_of_subalgebraSpectrumProperties k hS
  have hN := normalVarietyProperties_of_gradingProperties k hS hG
  obtain ⟨-, hch, hBeq, hWeq, -, hlast⟩ := id hcov
  apply IdealSheaves.isIdealSheaf_of_locally_generated hS hG hN
  intro R0 hR0W
  have hR0W' := hR0W
  rw [hWeq] at hR0W'
  simp only [Set.mem_iUnion] at hR0W'
  obtain ⟨A, hA, hR0A⟩ := hR0W'
  obtain ⟨hAaff, hAinv, hA0aff⟩ := hch A hA
  have hAB : LogRegularModels.spec A ⊆ B := by
    intro R hR
    rw [hBeq]
    exact Set.mem_biUnion hA hR
  obtain ⟨S, -, ⟨hSA, hgen⟩, hShom, hSne, hSnon⟩ :=
    IdealSheaves.exists_finite_homogeneous_generators_of_inv hS hG hN hD hinv hAaff hAinv hAB
  
  obtain ⟨h, hhS⟩ := hSnon
  have hh0 := hSne h hhS
  obtain ⟨l, hl⟩ := hShom h hhS
  have hl' : h ∈ F.grading.pc (fun _ => l 0) := by
    have : l = fun _ => l 0 := funext fun i => congrArg l (Subsingleton.elim i 0)
    rwa [this] at hl
  obtain ⟨c, hc⟩ := (F.mem_grading_iff (l 0) h).mp hl'
  obtain ⟨f, hf, hf0⟩ := hwt (-(l 0)) R0 hR0W
  have hdeg : ∃ g ∈ degreePart F A (-(l 0)), g ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hf0
    have h1 : f ∈ LogRegularModels.spanIn R0 (degreePart F A (-(l 0))) := by
      rw [← spanIn_weightIdeal hcov hA hR0A]
      exact wdi_subset_span hf
    have h2 : Submodule.span (↥R0) (degreePart F A (-(l 0))) = ⊥ := Submodule.span_eq_bot.mpr hno
    simpa [LogRegularModels.spanIn, h2] using h1
  obtain ⟨g, hg, hg0⟩ := hdeg
  have ht : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  have htl : F.gradingElement ^ (l 0) ≠ 0 := zpow_ne_zero _ ht
  have e : F.embedding (c * g) = h * (F.embedding g * F.gradingElement ^ (-(l 0))) := by
    rw [hc, map_mul, zpow_neg]
    calc F.embedding c * F.embedding g
        = F.embedding c * F.embedding g * (F.gradingElement ^ (l 0) * (F.gradingElement ^ (l 0))⁻¹) := by
          rw [mul_inv_cancel₀ htl, mul_one]
      _ = F.embedding c * F.gradingElement ^ (l 0) * (F.embedding g * (F.gradingElement ^ (l 0))⁻¹) := by
          ring
  have hx0 : F.embedding (c * g) ∈ LogRegularModels.radical A S := by
    refine ⟨?_, 1, ?_⟩
    · rw [e]
      exact A.mul_mem (hSA hhS) hg
    · rw [pow_one, e, mul_comm]
      exact wdi_smul hg (wdi_subset_span hhS)
  have hcg : c * g ≠ 0 := by
    refine mul_ne_zero ?_ hg0
    rintro rfl
    apply hh0
    rw [hc, map_zero, zero_mul]
  
  have hrad : ∀ {Y : Set L}, Y ⊆ LogRegularModels.radical A S →
      LogRegularModels.spanIn A Y ⊆ LogRegularModels.radical A S :=
    fun hY => spanIn_subset_radical hSA hY
  let J0 : Ideal (F.degreeZero A) :=
    { carrier := {x | F.embedding (x : K) ∈ LogRegularModels.radical A S}
      add_mem' := by
        intro x y hx hy
        show F.embedding ((x : K) + y) ∈ LogRegularModels.radical A S
        rw [map_add]
        exact hrad (Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩)
          (wdi_add (wdi_subset_span (Set.mem_insert _ _))
            (wdi_subset_span (Set.mem_insert_of_mem _ rfl)))
      zero_mem' := by
        show F.embedding ((0 : F.degreeZero A) : K) ∈ LogRegularModels.radical A S
        rw [ZeroMemClass.coe_zero, map_zero]
        exact hrad (Set.empty_subset _) wdi_zero
      smul_mem' := by
        intro c x hx
        show F.embedding ((c * x : F.degreeZero A) : K) ∈ LogRegularModels.radical A S
        rw [MulMemClass.coe_mul, map_mul]
        exact hrad (Set.singleton_subset_iff.mpr hx)
          (wdi_smul (show F.embedding (c : K) ∈ A from c.2) (wdi_subset_span rfl)) }
  have : Algebra.FiniteType k (F.degreeZero A) := (Subalgebra.fg_iff_finiteType _).mp hA0aff.1
  have : IsNoetherianRing (F.degreeZero A) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨t, ht'⟩ := (IsNoetherian.noetherian J0 : J0.FG)
  have htJ : ∀ x ∈ (t : Set (F.degreeZero A)), x ∈ J0 := fun x hx => ht' ▸ Submodule.subset_span hx
  refine ⟨F.degreeZero A, Subtype.val '' (t : Set (F.degreeZero A)), hA0aff, hR0A, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · intro R hR
    rw [wdi_chart hS F charts D hBeq hlast hA hSA hgen hR]
    apply Set.Subset.antisymm
    · intro y hy
      simp only [LogRegularModels.spanIn, SetLike.mem_coe] at hy ⊢
      refine Submodule.span_le.mpr ?_ hy
      intro z hz
      have hz' : (⟨z, hz.1⟩ : F.degreeZero A) ∈ J0 := hz
      rw [← ht'] at hz'
      have hA0R := wdi_le_of_mem_spec hR
      suffices hsuff : ∀ w ∈ Submodule.span (F.degreeZero A) (t : Set (F.degreeZero A)),
          (w : K) ∈ Submodule.span (↥R) (Subtype.val '' (t : Set (F.degreeZero A))) from
        hsuff _ hz'
      intro w hw
      induction hw using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span ⟨v, hv, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add v w _ _ hv hw => rw [AddMemClass.coe_add]; exact Submodule.add_mem _ hv hw
      | smul c v _ hv =>
          rw [smul_eq_mul, MulMemClass.coe_mul]
          have := Submodule.smul_mem (Submodule.span (↥R) (Subtype.val '' (t : Set (F.degreeZero A))))
            (⟨c, hA0R c.2⟩ : R) hv
          simpa [Subalgebra.smul_def] using this
    · apply IdealSheaves.spanIn_mono
      rintro _ ⟨x, hx, rfl⟩
      exact htJ x hx
  · by_contra hno
    push Not at hno
    have hbot : J0 = ⊥ := by
      rw [← ht']
      refine Ideal.span_eq_bot.mpr fun x hx => ?_
      exact Subtype.ext (hno _ ⟨x, hx, rfl⟩)
    have hmem : (⟨c * g, hx0.1⟩ : F.degreeZero A) ∈ J0 := hx0
    rw [hbot] at hmem
    exact hcg (congrArg Subtype.val ((Submodule.mem_bot _).mp hmem))

end Desingularization.WeakFactorization
