import Desingularization.WeakFactorization.CobordismEnds.ConstantTerms
import Desingularization.WeakFactorization.CobordismEnds.EndPredicates
import Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.LyingOverAndGradedCenters
import Desingularization.WeakFactorization.InvariantCharts.HomogenizedIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def LiesOverIdealChart (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k L) : Prop :=
  ∃ RY ∈ Y, LiesOver F.embedding R RY ∧ ∃ t ∈ I RY, t ≠ 0 ∧ F.gradingElement / F.embedding t ∈ R ∧ ∀ f ∈ I RY, F.embedding f / F.embedding t ∈ R

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem mem_of_mem_span_of_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : f ∈ R := by
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

private theorem icop_inv_mem_of_isUnit {L' : Type u} [Field L'] {S : Subring L'} {a : S} (ha : IsUnit a) :
    (a : L')⁻¹ ∈ S := by
  obtain ⟨w, rfl⟩ := ha
  have h1 : ((w : S) : L') * ((w⁻¹ : Sˣ) : S) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact ((w⁻¹ : Sˣ) : S).2

private theorem icop_isUnit_of_inv_mem {L' : Type u} [Field L'] {S : Subring L'} {a : S} (ha : (a : L') ≠ 0)
    (hinv : (a : L')⁻¹ ∈ S) : IsUnit a := by
  refine isUnit_iff_exists_inv.2 ⟨⟨(a : L')⁻¹, hinv⟩, ?_⟩
  apply Subtype.ext
  simp [ha]

private theorem icop_span_map {R₀ : Subalgebra k K} {R : Subalgebra k L} (e : K →ₐ[k] L)
    (hR : ∀ r ∈ R₀, e r ∈ R) {S : Set K} {f : K} (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ S) :
    e f ∈ _root_.Desingularization.LogRegularModels.spanIn R (e '' S) := by
  change f ∈ Submodule.span R₀ S at hf
  change e f ∈ Submodule.span R (e '' S)
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : e (a • x) = (⟨e a, hR a a.2⟩ : R) • e x := by
      simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]
    rw [h]; exact Submodule.smul_mem _ _ hx

private theorem icop_div_mem {R₀ : Subalgebra k K} {R : Subalgebra k L} (e : K →ₐ[k] L)
    (hR : ∀ r ∈ R₀, e r ∈ R) {S : Set K} {d : L} (hS : ∀ s ∈ S, e s / d ∈ R) {f : K}
    (hf : f ∈ _root_.Desingularization.LogRegularModels.spanIn R₀ S) : e f / d ∈ R := by
  change f ∈ Submodule.span R₀ S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_div]; exact R.add_mem hx hy
  | smul a x _ hx =>
    simp only [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]
    exact R.mul_mem (hR a a.2) hx

private theorem icop_exists_div_mem {R : Subalgebra k L} [IsLocalRing R] {T : Set L} {z : L} (hz : z ≠ 0)
    (hT : ∀ x ∈ T, x / z ∈ R) (hzT : z ∈ _root_.Desingularization.LogRegularModels.spanIn R T) : ∃ t ∈ T, t ≠ 0 ∧ z / t ∈ R := by
  change z ∈ Submodule.span R T at hzT
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 hzT
  let u : Fin n → R := fun i => c i * ⟨(g i : L) / z, hT _ (g i).2⟩
  have hu : ∑ i, u i = 1 := by
    apply Subtype.ext
    have : ((∑ i, u i : R) : L) = (∑ i, c i • (g i : L)) / z := by
      rw [Finset.sum_div]
      push_cast [u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    rw [this, hsum, div_self hz]; rfl
  have : ∃ i, IsUnit (u i) := by
    by_contra hno
    simp only [not_exists] at hno
    have hmem : ∑ i, u i ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ fun i _ => (IsLocalRing.mem_maximalIdeal _).2 (hno i)
    rw [hu] at hmem
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hmem)
  obtain ⟨i, hi⟩ := this
  have hw : IsUnit (⟨(g i : L) / z, hT _ (g i).2⟩ : R) := isUnit_of_mul_isUnit_right hi
  have hinv := icop_inv_mem_of_isUnit (S := R.toSubring) hw
  have hne : ((g i : L) / z) ≠ 0 := by
    intro h0
    have : (⟨(g i : L) / z, hT _ (g i).2⟩ : R) = 0 := Subtype.ext h0
    rw [this] at hw
    exact not_isUnit_zero hw
  refine ⟨g i, (g i).2, fun h => hne (by simp [h]), ?_⟩
  simpa [inv_div] using hinv

private theorem icop_le_of_mem_spec {L' : Type u} [Field L'] [Algebra k L'] {A R' : Subalgebra k L'}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.spec A) : ∀ x ∈ A, x ∈ R' := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem icop_dominates_trans {L' : Type u} [Field L'] [Algebra k L'] {A B C : Subalgebra k L'}
    (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem icop_eq_of_dominates (e : K →ₐ[k] L) {Y : _root_.Desingularization.LogRegularModels.Model k K} (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y)
    {R : Subalgebra k L} [IsLocalRing R] {R1 R2 : Subalgebra k K} (h1 : R1 ∈ Y) (h2 : R2 ∈ Y)
    (d1 : _root_.Desingularization.LogRegularModels.Dominates R (R1.map e)) (d2 : _root_.Desingularization.LogRegularModels.Dominates R (R2.map e)) : R1 = R2 := by
  let A : LocalSubring L := { toSubring := R.toSubring, isLocalRing := inferInstanceAs (IsLocalRing R) }
  obtain ⟨B, hB⟩ := A.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hB
  have hRB : ∀ x ∈ R, x ∈ B := fun x hx => hle (show x ∈ R.toSubring from hx)
  let B' : Subalgebra k L :=
    { B.toSubring with algebraMap_mem' := fun c => hRB _ (R.algebraMap_mem c) }
  let O : Subalgebra k K := B'.comap e
  have hO : ∀ x, x ∈ O ↔ e x ∈ B := fun x => Iff.rfl
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rw [hO, hO, map_inv₀]
    exact B.mem_or_inv_mem (e x)
  have hdom : ∀ R' : Subalgebra k K, _root_.Desingularization.LogRegularModels.Dominates R (R'.map e) → _root_.Desingularization.LogRegularModels.Dominates O R' := by
    intro R' d
    refine ⟨fun y hy => (hO y).2 (hRB _ (d.1 ⟨y, hy, rfl⟩)), ?_⟩
    rintro y ⟨hyR', hyn⟩
    have hey : e y ∈ _root_.Desingularization.LogRegularModels.nonUnits (R'.map e) := by
      refine ⟨⟨y, hyR', rfl⟩, ?_⟩
      rintro ⟨_, hne, z, hz, hzy⟩
      apply hyn
      have hy0 : y ≠ 0 := fun h => hne (by simp [h])
      have : z = y⁻¹ := by
        apply e.toRingHom.injective
        change e z = e y⁻¹
        rw [map_inv₀]; exact hzy
      exact ⟨hyR', hy0, this ▸ hz⟩
    obtain ⟨heyR, heyn⟩ := d.2 hey
    refine ⟨(hO y).2 (hRB _ heyR), ?_⟩
    rintro ⟨hyO, hy0, hyinv⟩
    apply heyn
    have he0 : e y ≠ 0 := by simpa using hy0
    have hinvB : (e y)⁻¹ ∈ B := by rw [← map_inv₀]; exact (hO _).1 hyinv
    have hu : IsUnit (Subring.inclusion hle (⟨e y, heyR⟩ : R.toSubring)) :=
      icop_isUnit_of_inv_mem (S := B.toSubring) he0 hinvB
    have hu' : IsUnit (⟨e y, heyR⟩ : R.toSubring) := isUnit_of_map_unit _ _ hu
    exact ⟨heyR, he0, icop_inv_mem_of_isUnit (S := R.toSubring) hu'⟩
  exact hY.2 R1 h1 R2 h2 O hval (hdom R1 d1) (hdom R2 d2)

private theorem icop_exists_center (e : K →ₐ[k] L) {V : Subalgebra k K} {R : Subalgebra k L} [IsLocalRing R]
    (hVR : V.map e ≤ R) : ∃ RV ∈ _root_.Desingularization.LogRegularModels.spec V, _root_.Desingularization.LogRegularModels.Dominates R (RV.map e) := by
  classical
  have hV : ∀ v : V, e v ∈ R := fun v => hVR ⟨v, v.2, rfl⟩
  let φ : V →+* R := ((e.toRingHom.comp V.val.toRingHom).codRestrict R.toSubring (fun v => hV v))
  have hφ : ∀ v : V, ((φ v : R) : L) = e v := fun v => rfl
  let p : Ideal V := (IsLocalRing.maximalIdeal R).comap φ
  have hp : p.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal R)
  have hnotp : ∀ b : V, b ∉ p ↔ IsUnit (φ b) := by
    intro b
    change ¬ (φ b ∈ IsLocalRing.maximalIdeal R) ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt V p, ⟨p, hp, rfl⟩, ?_⟩
  
  have hfrac : ∀ y ∈ _root_.Desingularization.LogRegularModels.localizationAt V p, ∃ a b : V, b ∉ p ∧ y = (a : K) / b := by
    intro y hy
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
      (fun x y _ _ hx hy => ?_) hy
    · rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    · exact ⟨algebraMap k V c, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
    · obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      have hb0' : (b' : K) ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact p.zero_mem)
      refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      push_cast
      field_simp
    · obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
      push_cast
      rw [div_mul_div_comm]
  have hunit : ∀ b : V, b ∉ p → (e b)⁻¹ ∈ R := by
    intro b hb
    have := icop_inv_mem_of_isUnit (S := R.toSubring) ((hnotp b).1 hb)
    simpa [hφ] using this
  have hle : ∀ y ∈ _root_.Desingularization.LogRegularModels.localizationAt V p, e y ∈ R := by
    intro y hy
    obtain ⟨a, b, hb, rfl⟩ := hfrac y hy
    rw [map_div₀, div_eq_mul_inv]
    exact R.mul_mem (hV a) (hunit b hb)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hle y hy
  · rintro _ ⟨⟨y, hy, rfl⟩, hyn⟩
    refine ⟨hle y hy, ?_⟩
    rintro ⟨_, hne, hinv⟩
    apply hyn
    obtain ⟨a, b, hb, rfl⟩ := hfrac y hy
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
    have ha0 : (a : K) ≠ 0 := fun h => hne (by simp [h])
    have hea0 : e a ≠ 0 := by simpa using ha0
    
    have ha : a ∉ p := by
      rw [hnotp]
      refine icop_isUnit_of_inv_mem (S := R.toSubring) (by simpa [hφ] using hea0) ?_
      have : (e a)⁻¹ = (e ((a : K) / b))⁻¹ * (e b)⁻¹ := by
        have heb0 : e b ≠ 0 := by simpa using hb0
        rw [map_div₀]; field_simp
      simp only [hφ]
      rw [this]
      exact R.mul_mem hinv (hunit b hb)
    refine ⟨⟨(a : K) / b, hy, rfl⟩, hne, ⟨(b : K) / a, ?_, ?_⟩⟩
    · change (b : K) / a ∈ _root_.Desingularization.LogRegularModels.localizationAt V p
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2))
        (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
    · change e ((b : K) / a) = (e ((a : K) / b))⁻¹
      rw [map_div₀, map_div₀, inv_div]

private theorem icop_mem_normalization {B : Subalgebra k L} {x : L} (hx : x ∈ B) :
    x ∈ _root_.Desingularization.LogRegularModels.normalization B := by
  apply Algebra.subset_adjoin
  exact (isIntegral_algebraMap : IsIntegral B (algebraMap B L ⟨x, hx⟩))

theorem liesOverIdealChart_of_mem_span (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k L}
    (hRB : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) {V : Subalgebra k K} (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y)
    {S : Set K} (hSV : S ⊆ V) (hIS : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec V, I R' = _root_.Desingularization.LogRegularModels.spanIn R' S) (hVR : V.map F.embedding ≤ R)
    (hμR : F.gradingElement ∈ R) (hsp : F.gradingElement ∈ _root_.Desingularization.LogRegularModels.spanIn R (F.embedding '' S)) : LiesOverIdealChart F Y I R := by
  classical
  haveI : IsLocalRing R := (hH.15 R hRB).toIsLocalRing
  obtain ⟨RV, hRVspec, hdomV⟩ := icop_exists_center F.embedding hVR
  have hRVY : RV ∈ Y := hVY hRVspec
  have hIRV : I RV = _root_.Desingularization.LogRegularModels.spanIn RV S := hIS RV hRVspec
  have hRVR : ∀ r ∈ RV, F.embedding r ∈ R := fun r hr => hdomV.1 ⟨r, hr, rfl⟩
  have hμ0 : F.gradingElement ≠ 0 := fun h => F.transcendental (h ▸ isAlgebraic_zero)
  have hSR : ∀ s ∈ S, F.embedding s ∈ R := fun s hs => hVR ⟨s, hSV hs, rfl⟩
  have hsp' : F.gradingElement ∈ Submodule.span R (F.embedding '' S) := hsp
  have key : ∃ t ∈ S, F.embedding t ≠ 0 ∧ F.gradingElement / F.embedding t ∈ R ∧
      ∀ s ∈ S, F.embedding s / F.embedding t ∈ R := by
    obtain ⟨R₁, hR₁, hdom₁⟩ := hH.dominates R hRB
    obtain ⟨R₀, hR₀, j, hjG, hj0, A, hA, hR₁A, hdom₀⟩ := hR₁
    obtain ⟨RY, hRY, hchart, hlies⟩ := hR₀
    have hR₀R : ∀ x ∈ R₀, x ∈ R := fun x hx => hdom₁.1 (hdom₀.1 hx)
    by_cases hμR₀ : F.gradingElement ∈ R₀
    · have hsep : ∀ RY' ∈ Y, LiesOver F.embedding R₀ RY' → RY' = RV := fun RY' h h' =>
        icop_eq_of_dominates F.embedding hH.1 h hRVY
          (icop_dominates_trans hdom₁ (icop_dominates_trans hdom₀ h')) hdomV
      have hdivj : ∀ x ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
          (fun _ => SemistableReduction.BirationalAlgebra.oneIdeal) R₀, x / j ∈ R := by
        intro x hx
        apply hdom₁.1
        apply icop_le_of_mem_spec hR₁A
        rw [hA]
        exact icop_mem_normalization (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
      have hRYV : RY = RV := hsep RY hRY hlies
      have hμG : F.gradingElement ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
          (fun _ => SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
        refine Or.inl ⟨hμR₀, Submodule.subset_span ⟨1, Set.mem_univ _, RY, hRY, hlies, 1, ?_, ?_⟩⟩
        · simp only [cobordismIdeals, one_ne_zero, if_false]
          exact RY.one_mem
        · simp
      have heS : ∀ s ∈ S, F.embedding s ∈ gradedIdeal F.embedding F.gradingElement Y (cobordismIdeals I)
          (fun _ => SemistableReduction.BirationalAlgebra.oneIdeal) R₀ := by
        intro s hs
        refine Or.inl ⟨hμR₀, Submodule.subset_span ⟨0, Set.mem_univ _, RY, hRY, hlies, s, ?_, ?_⟩⟩
        · simp only [cobordismIdeals, if_true]
          rw [hRYV, hIRV]
          exact Submodule.subset_span hs
        · simp
      have hjspan : j ∈ _root_.Desingularization.LogRegularModels.spanIn R (F.embedding '' S) := by
        rcases hjG with ⟨_, hj⟩ | ⟨h, _⟩
        swap
        · exact absurd hμR₀ h
        change j ∈ Submodule.span R₀ _ at hj
        change j ∈ Submodule.span R _
        refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R (F.embedding '' S))
          ?_ (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) ?_ hj
        · intro x hx
          obtain ⟨a, -, RY', hRY', hlies', g, hg, rfl⟩ := hx
          obtain rfl := hsep RY' hRY' hlies'
          cases a with
          | zero =>
            simp only [cobordismIdeals, if_true] at hg
            rw [hIRV] at hg
            have h := icop_span_map F.embedding hRVR hg
            change F.embedding g ∈ Submodule.span R _ at h
            simpa using h
          | succ n =>
            simp only [cobordismIdeals, Nat.succ_ne_zero, if_false] at hg
            have hg' : F.embedding g * F.gradingElement ^ n ∈ R :=
              R.mul_mem (hRVR g hg) (R.pow_mem hμR n)
            have : F.embedding g * F.gradingElement ^ (1 * ((n + 1 : ℕ) : ℤ)) =
                (⟨_, hg'⟩ : R) • F.gradingElement := by
              rw [Subalgebra.smul_def, smul_eq_mul, one_mul, zpow_natCast, pow_succ, mul_assoc]
            rw [this]
            exact Submodule.smul_mem _ _ hsp'
        · intro a x _ hx
          have : a • x = (⟨a, hR₀R a a.2⟩ : R) • x := by
            rw [Subalgebra.smul_def, Subalgebra.smul_def]
          rw [this]
          exact Submodule.smul_mem _ _ hx
      obtain ⟨_, ⟨t, ht, rfl⟩, ht0, hjt⟩ := icop_exists_div_mem (T := F.embedding '' S) hj0
        (by rintro _ ⟨s, hs, rfl⟩; exact hdivj _ (heS s hs)) hjspan
      refine ⟨t, ht, ht0, ?_, fun s hs => ?_⟩
      · rw [show F.gradingElement / F.embedding t = F.gradingElement / j * (j / F.embedding t) by
          field_simp]
        exact R.mul_mem (hdivj _ hμG) hjt
      · rw [show F.embedding s / F.embedding t = F.embedding s / j * (j / F.embedding t) by
          field_simp]
        exact R.mul_mem (hdivj _ (heS s hs)) hjt
    · have hμinv : F.gradingElement⁻¹ ∈ R := by
        rcases hchart with h | h
        · exact absurd (icop_le_of_mem_spec h _ (Algebra.subset_adjoin (Or.inr rfl))) hμR₀
        · exact hR₀R _ (icop_le_of_mem_spec h _ (Algebra.subset_adjoin (Or.inr rfl)))
      have hT : ∀ x ∈ F.embedding '' S, x / F.gradingElement ∈ R := by
        rintro _ ⟨s, hs, rfl⟩
        rw [div_eq_mul_inv]
        exact R.mul_mem (hSR s hs) hμinv
      obtain ⟨_, ⟨t, ht, rfl⟩, ht0, hμt⟩ := icop_exists_div_mem hμ0 hT hsp
      refine ⟨t, ht, ht0, hμt, fun s hs => ?_⟩
      rw [show F.embedding s / F.embedding t =
          F.embedding s / F.gradingElement * (F.gradingElement / F.embedding t) by field_simp]
      exact R.mul_mem (hT _ ⟨s, hs, rfl⟩) hμt
  obtain ⟨t, ht, het, hμt, hst⟩ := key
  refine ⟨RV, hRVY, hdomV, t, ?_, fun h => het (by simp [h]), hμt, ?_⟩
  · rw [hIRV]; exact Submodule.subset_span ht
  · intro f hf
    rw [hIRV] at hf
    exact icop_div_mem F.embedding hRVR hst hf

end

end Desingularization.WeakFactorization.CobordismEnds
