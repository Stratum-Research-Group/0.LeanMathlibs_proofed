import Desingularization.WeakFactorization.QuotientsAsBlowups.DominationOfQuotients
import Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousDenominators
import Desingularization.WeakFactorization.QuotientsAsBlowups.MaximalIdealExtension.DominatingLocalRings
import Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousUnitGenerator
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem qnb_hp_mul (F : GradedExtension k K L) {a b : ℤ} {x y : L}
    (hx : x ∈ F.homogeneousPart a) (hy : y ∈ F.homogeneousPart b) : x * y ∈ F.homogeneousPart (a + b) :=
  F.grading.mul _ _ x y hx hy

private theorem qnb_hp_pow (F : GradedExtension k K L) {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) :
    ∀ n : ℕ, x ^ n ∈ F.homogeneousPart ((n : ℤ) * a)
  | 0 => by
    have h0 : (fun _ : Fin 1 => ((0 : ℕ) : ℤ) * a) = 0 := by funext; simp
    show (x ^ 0) ∈ F.grading.pc (fun _ => ((0 : ℕ) : ℤ) * a)
    rw [h0, pow_zero]
    exact F.grading.one
  | n + 1 => by
    rw [pow_succ]
    have := qnb_hp_mul F (qnb_hp_pow F hx n) hx
    convert this using 2
    push_cast
    ring

private theorem qnb_deg_unique (F : GradedExtension k K L) {a b : ℤ} {x : L} (hx0 : x ≠ 0)
    (ha : x ∈ F.homogeneousPart a) (hb : x ∈ F.homogeneousPart b) : a = b := by
  by_contra h
  have hne : (fun _ : Fin 1 => a) ≠ (fun _ => b) := fun e => h (congrFun e 0)
  exact hx0 (Submodule.disjoint_def.1 (F.grading.indep.pairwiseDisjoint hne) x ha hb)

private theorem qnb_isInvariant_adjoin (F : GradedExtension k K L) {A : Subalgebra k L}
    (hA : F.grading.IsInvariant A) (R : Subalgebra k K) :
    F.grading.IsInvariant (Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A : Set L))) := by
  set C := Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A : Set L)) with hCdef
  set M : Submodule k L := ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule C with hMdef
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    refine Submodule.iSup_induction (motive := fun x => ∀ y ∈ M, x * y ∈ M) _ hx ?_ ?_ ?_
    · intro l x hx y hy
      refine Submodule.iSup_induction (motive := fun y => x * y ∈ M) _ hy ?_ ?_ ?_
      · intro l' y hy
        exact Submodule.mem_iSup_of_mem (l + l') (Submodule.mem_inf.2
          ⟨F.grading.mul l l' x y (Submodule.mem_inf.1 hx).1 (Submodule.mem_inf.1 hy).1,
            C.mul_mem (Submodule.mem_inf.1 hx).2 (Submodule.mem_inf.1 hy).2⟩)
      · rw [mul_zero]; exact M.zero_mem
      · intro y1 y2 h1 h2; rw [mul_add]; exact M.add_mem h1 h2
    · intro y _; rw [zero_mul]; exact M.zero_mem
    · intro x1 x2 h1 h2 y hy; rw [add_mul]; exact M.add_mem (h1 y hy) (h2 y hy)
  let D : Subalgebra k L :=
    { carrier := M
      mul_mem' := fun hx hy => hmul _ hx _ hy
      add_mem' := fun hx hy => M.add_mem hx hy
      algebraMap_mem' := fun c => by
        show algebraMap k L c ∈ M
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2
          ⟨(F.grading.pc 0).smul_mem c F.grading.one, C.smul_mem C.one_mem c⟩) }
  have hCD : C ≤ D := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨r, hr, rfl⟩ | hx)
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2
        ⟨map_mem_degree_zero F r, Algebra.subset_adjoin (Or.inl ⟨r, hr, rfl⟩)⟩)
    · have h1 : x ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA hx
      have h2 : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A) ≤ M :=
        iSup_mono fun l => inf_le_inf_left _ (by intro y hy; exact Algebra.subset_adjoin (Or.inr hy))
      exact h2 h1
  intro x hx
  exact hCD hx

theorem side_quotient_subset_normalizedBlowup (F : GradedExtension k K L) (hV : IntegralOverWeightedGenerators F) (hQ : QuotientMemSpec F) (hL : ExistsDominatingLocalRing F) (hSp : DegreeSpanSelection F) (hGU : HomogeneousUnitGenerator F)
    {charts charts' : Set (Subalgebra k L)} {T : Subalgebra k L → Set L} {Ba Bside : _root_.Desingularization.LogRegularModels.Model k L}
    {Wa Wside : _root_.Desingularization.LogRegularModels.Model k K} {s : ℤ} {Nw : ℕ} (hs : s = 1 ∨ s = -1) (hNw : 0 < Nw)
    (hBa : Ba = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A) (hWa : Wa = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A))
    (hBs : Bside = ⋃ A ∈ charts', _root_.Desingularization.LogRegularModels.spec A) (hWs : Wside = ⋃ A ∈ charts', _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) (hsub : Bside ⊆ Ba)
    (hch : ∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A ∧ A = Algebra.adjoin k (T A) ∧
      ∀ y ∈ T A, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw))
    (hch' : ∀ A ∈ charts', F.grading.IsInvariant A ∧ ∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ A ∧ ∃ m : ℤ, m ≠ 0 ∧ w ∈ F.homogeneousPart m)
    (hsat : ∀ A ∈ charts, ∀ R ∈ Ba, F.degreeZero A ≤ F.degreeZero R → R ∈ _root_.Desingularization.LogRegularModels.spec A)
    (hside : ∀ A ∈ charts, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, (R ∈ Bside ↔ ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ m : ℤ, 0 < s * m ∧ f ∈ F.homogeneousPart m)) :
    Wside ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup Wa (weightIdeal F charts (s * Nw)) := by
  have SP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hμ : F.gradingElement ≠ 0 := fun h => F.transcendental (by rw [h]; exact isAlgebraic_zero)
  have hinj : Function.Injective F.embedding := F.embedding.toRingHom.injective
  intro R' hR'
  rw [hWs] at hR'
  obtain ⟨A', hA', hR'A'⟩ := Set.mem_iUnion₂.1 hR'
  obtain ⟨hA'inv, w, hwA', hw0, hwi, m, hm0, hwm⟩ := hch' A' hA'
  have hR'spec := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'A'
  have hR'loc := hR'spec.1
  have hle0 : F.degreeZero A' ≤ R' := hR'spec.2.1
  
  have hCinv := qnb_isInvariant_adjoin F hA'inv R'
  have hR'C : ∀ x ∈ R', F.embedding x ∈ Algebra.adjoin k (F.embedding '' (R' : Set K) ∪ (A' : Set L)) :=
    fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hC0 : ∀ c ∈ Algebra.adjoin k (F.embedding '' (R' : Set K) ∪ (A' : Set L)),
      c ∈ F.homogeneousPart 0 → ∃ x ∈ R', F.embedding x = c := by
    intro c hc hc0
    have hspan := hSp A' R' hA'inv 0 c hc hc0
    have hle : Submodule.span k {x | ∃ r ∈ R', ∃ a ∈ A', a ∈ F.homogeneousPart 0 ∧ x = F.embedding r * a} ≤
        Subalgebra.toSubmodule (R'.map F.embedding) := by
      rw [Submodule.span_le]
      rintro x ⟨r, hr, a, ha, ha0, rfl⟩
      obtain ⟨g, hg⟩ := (F.mem_grading_iff 0 a).1 ha0
      have hga : F.embedding g = a := by rw [hg, zpow_zero, mul_one]
      have hgR : g ∈ R' := hle0 (show F.embedding g ∈ A' by rw [hga]; exact ha)
      exact Subalgebra.mem_map.2 ⟨r * g, R'.mul_mem hr hgR, by rw [map_mul, hga]⟩
    obtain ⟨x, hx, hxc⟩ := Subalgebra.mem_map.1 (hle hspan)
    exact ⟨x, hx, hxc⟩
  have hdeg0C : F.degreeZero (Algebra.adjoin k (F.embedding '' (R' : Set K) ∪ (A' : Set L))) = R' := by
    refine le_antisymm (fun x hx => ?_) (fun x hx => hR'C x hx)
    obtain ⟨y, hy, hyx⟩ := hC0 _ hx (map_mem_degree_zero F x)
    rwa [hinj hyx] at hy
  
  obtain ⟨Sb, hSbloc, hCSb, hdomb⟩ := hL _ R' hCinv hR'loc hR'C hC0
  obtain ⟨S, ⟨hSC, hSbS⟩, -⟩ := SP.centre hSbloc hCSb
  have hSCspec := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hSC
  have hSA' : S ∈ _root_.Desingularization.LogRegularModels.spec A' := mem_spec_of_mem_spec_adjoin F hR'A' hSC
  have hSside : S ∈ Bside := by rw [hBs]; exact Set.mem_iUnion₂.2 ⟨A', hA', hSA'⟩
  have hSBa : S ∈ Ba := hsub hSside
  have hSBa' := hSBa
  rw [hBa] at hSBa'
  obtain ⟨A, hA, hSA⟩ := Set.mem_iUnion₂.1 hSBa'
  
  have hS0spec : F.degreeZero S ∈ _root_.Desingularization.LogRegularModels.spec R' := by
    rw [← hdeg0C]
    exact hQ _ S hCinv ⟨w, Algebra.subset_adjoin (Or.inr hwA'), hw0, Algebra.subset_adjoin (Or.inr hwi),
      m, hm0, hwm⟩ hSC
  have hR'le : R' ≤ F.degreeZero S := fun x hx => hSCspec.2.1 (hR'C x hx)
  have hdomR' : _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero S) R' := by
    refine ⟨hR'le, fun x hx => ⟨hR'le hx.1, fun hu => ?_⟩⟩
    refine (hdomb.2 hx).2 ⟨?_, hu.2.1, ?_⟩
    · exact hSbS.1 hu.1
    · exact hSbS.1 hu.2.2
  have hR'eq : F.degreeZero S = R' :=
    (SP.centre (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hS0spec).1
      hR'le).unique ⟨hS0spec, le_rfl, subset_rfl⟩ ⟨SP.self hR'loc, hdomR'⟩
  have toS : ∀ x ∈ R', F.embedding x ∈ S := fun x hx => by rw [← hR'eq] at hx; exact hx
  have ofS : ∀ x, F.embedding x ∈ S → x ∈ R' := fun x hx => by rw [← hR'eq]; exact hx
  
  obtain ⟨hAch, hAinv, hAT, hTd⟩ := hch A hA
  have hSAspec := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hSA
  have hSloc := hSAspec.1
  have hAS : A ≤ S := hSAspec.2.1
  obtain ⟨f, hfA, hfu, m', hsm', hfm'⟩ := ((hside A hA S hSA).1 hSside)
  obtain ⟨y, hyT, δ, hyδ, hsδ, hyu⟩ := hGU (T A) S s hSloc (fun y hy => (hTd y hy).imp fun _ h => h.1)
    (by rw [← hAT]; exact hAS) f m' (by rw [← hAT]; exact hfA) hfu hfm' hsm'
  obtain ⟨δ', hyδ', hdiv⟩ := hTd y hyT
  have hδδ' : δ = δ' := qnb_deg_unique F hyu.2.1 hyδ hyδ'
  subst hδδ'
  have hδ0 : δ ≠ 0 := fun h => by rw [h, mul_zero] at hsδ; exact lt_irrefl 0 hsδ
  obtain ⟨q, hq⟩ := hdiv hδ0
  have hyA : y ∈ A := by rw [hAT]; exact Algebra.subset_adjoin hyT
  have key : (q : ℤ) * δ = s * Nw := by
    have h1 : (Nw : ℤ) = |δ| * q := by rw [hq]; push_cast [Int.natCast_natAbs]; ring
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)] at h1; rw [h1]; ring
    · rw [abs_of_neg (by linarith)] at h1; rw [h1]; ring
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  
  have huA : y ^ q ∈ A := pow_mem hyA q
  have hudeg : y ^ q ∈ F.homogeneousPart (s * Nw) := by rw [← key]; exact qnb_hp_pow F hyδ q
  have huS : _root_.Desingularization.LogRegularModels.IsUnitIn S (y ^ q) :=
    ⟨pow_mem hyu.1 q, pow_ne_zero _ hyu.2.1, by rw [← inv_pow]; exact pow_mem hyu.2.2 q⟩
  obtain ⟨j, hju⟩ := (F.mem_grading_iff (s * Nw) (y ^ q)).1 hudeg
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hju
    exact huS.2.1 hju
  
  have hdegA : F.degreeZero A ≤ R' := fun x hx => ofS x (hAS hx)
  obtain ⟨R0, ⟨hR0spec, hR0dom⟩, -⟩ := SP.centre hR'loc hdegA
  have hR0Wa : R0 ∈ Wa := by rw [hWa]; exact Set.mem_iUnion₂.2 ⟨A, hA, hR0spec⟩
  have huC : F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)) ∈
      Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L)) := by
    rw [← hju]; exact Algebra.subset_adjoin (Or.inr huA)
  have hjJ : j ∈ weightIdeal F charts (s * Nw) R0 := by
    unfold weightIdeal _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span ⟨A, hA, hR0spec, huC⟩
  
  have hR0S : ∀ r ∈ R0, F.embedding r ∈ S := fun r hr => toS r (hR0dom.1 hr)
  have hchartS : ∀ A₁ ∈ charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A₁) →
      Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A₁ : Set L)) ≤ S := by
    intro A₁ hA₁ hR0A₁
    have hle1 : F.degreeZero A₁ ≤ F.degreeZero S := fun x hx =>
      hR'le (hR0dom.1 ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR0A₁).2.1 hx))
    have hSA₁ := hsat A₁ hA₁ S hSBa hle1
    have hA₁S : A₁ ≤ S := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hSA₁).2.1
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro _ ⟨r, hr, rfl⟩; exact hR0S r hr
    · intro x hx; exact hA₁S hx
  have hmono := monomial_mem_of_mem_coefficients F (s * Nw) hR0S hchartS
  have hB0R' : Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset (fun r hr => hR0dom.1 hr) ?_)
    rintro _ ⟨g, hg, rfl⟩
    apply ofS
    have hm := hmono g hg
    have hexp : F.embedding (g / j) = (F.embedding g * F.gradingElement ^ (s * (Nw : ℤ))) * (y ^ q)⁻¹ := by
      have hej : F.embedding j ≠ 0 := (map_ne_zero _).2 hj0
      have hμl : F.gradingElement ^ (s * (Nw : ℤ)) ≠ 0 := zpow_ne_zero _ hμ
      rw [hju, map_div₀]
      field_simp
    rw [hexp]
    exact S.mul_mem hm huS.2.2
  have hSnorm := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint
    ⟨A, hAch, hSA⟩).2.1
  have hNle : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0)) ≤ R' := by
    refine Algebra.adjoin_le (fun z hz => ?_)
    apply ofS
    apply hSnorm
    rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isIntegral_iff_forall_isValuationSubalgebra]
    intro O hO hSO
    have hO0 : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (O.comap F.embedding) := by
      intro x
      rcases hO (F.embedding x) with h | h
      · exact Or.inl h
      · right
        show F.embedding x⁻¹ ∈ O
        rw [map_inv₀]; exact h
    have hB0O : Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0) ≤
        O.comap F.embedding := fun x hx => hSO (toS x (hB0R' hx))
    exact ((Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isIntegral_iff_forall_isValuationSubalgebra k).1
      hz) _ hO0 hB0O
  
  have hW := exists_integral_of_weight_condition F hV hs hNw hA hAT hTd hR0spec hj0 huC
  rw [← hju] at hW
  have hu0 : y ^ q ≠ 0 := huS.2.1
  have hR'N : R' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0))) := by
    refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.2 ⟨hR'loc, hNle, ?_⟩
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, hab⟩ := hSAspec.2.2 _ (toS x hx)
    obtain ⟨p, hp, hpiff, -, -⟩ := SP.atPrime hAS hSA
    have hbp : (⟨b, hb⟩ : A) ∉ p := fun h => (hpiff _).1 h hbu
    obtain ⟨n, b1, hb1A, hb1n, hb1p, hxb1⟩ := exists_homogeneous_denominator F hAinv ⟨a, ha⟩ ⟨b, hb⟩ hbp hab
    have hb1u : _root_.Desingularization.LogRegularModels.IsUnitIn S b1 := by
      by_contra h
      exact hb1p ((hpiff _).2 h)
    have hβ0 : b1 ^ Nw ≠ 0 := pow_ne_zero _ hb1u.2.1
    have he : ((Nw : ℕ) : ℤ) * n = (s * n) * (s * Nw) := by linear_combination (-((n : ℤ) * Nw)) * hss
    have hβA : b1 ^ Nw ∈ A := pow_mem hb1A Nw
    have hβdeg : b1 ^ Nw ∈ F.homogeneousPart ((s * n) * (s * Nw)) := by
      rw [← he]; exact qnb_hp_pow F hb1n Nw
    have hαA : F.embedding x * b1 ^ Nw ∈ A := by
      have : F.embedding x * b1 ^ Nw = (F.embedding x * b1) * b1 ^ (Nw - 1) := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hNw]
      rw [this]; exact A.mul_mem hxb1 (pow_mem hb1A _)
    have hαdeg : F.embedding x * b1 ^ Nw ∈ F.homogeneousPart ((s * n) * (s * Nw)) := by
      have := qnb_hp_mul F (map_mem_degree_zero F x) (qnb_hp_pow F hb1n Nw)
      rw [← he]; convert this using 2; ring
    obtain ⟨xa, hxa, hxae⟩ := hW (s * n) _ hαA hαdeg
    obtain ⟨xb, hxb, hxbe⟩ := hW (s * n) _ hβA hβdeg
    have hU0 : (y ^ q) ^ (-(s * n)) ≠ 0 := zpow_ne_zero _ hu0
    have hxb0 : xb ≠ 0 := by
      rintro rfl
      rw [map_zero] at hxbe
      exact mul_ne_zero hβ0 hU0 hxbe.symm
    refine ⟨xa, Algebra.subset_adjoin hxa, xb, Algebra.subset_adjoin hxb,
      ⟨hNle (Algebra.subset_adjoin hxb), hxb0, ofS _ ?_⟩, ?_⟩
    · rw [map_inv₀, hxbe, mul_inv, ← zpow_neg, neg_neg, ← inv_pow]
      exact S.mul_mem (pow_mem hb1u.2.2 Nw) (zpow_mem_of_inv_mem huS.1 huS.2.2 _)
    · apply hinj
      rw [map_div₀, hxae, hxbe, mul_div_mul_right _ _ hU0, mul_div_assoc, div_self hβ0, mul_one]
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq]
  exact ⟨R0, hR0Wa, j, hjJ, hj0, _, rfl, hR'N, hR0dom⟩

end Desingularization.WeakFactorization.QuotientsAsBlowups
