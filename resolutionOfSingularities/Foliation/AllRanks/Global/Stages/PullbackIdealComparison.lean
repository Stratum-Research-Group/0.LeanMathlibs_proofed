import Foliation.AllRanks.Global.Stages.TangentBasesComparison
import Foliation.AllRanks.Global.Stages.PullbackIdealQuasiCoherence

noncomputable section

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra ChartGradings Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Resolution Curves.GlobalStep

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem exists_liesOver_of_toE_le [Desingularization.PerfectBaseField k] {X V : Model k K} {π : IdealSheaf k K}
    (hWm : ∃ W, Statement.RationalCharts.IsNormalizedBlowupModel X π W ∧ IsOpenSubspace V W) {base : Subalgebra k K} (hbV : spec base ⊆ V)
    {B : Subalgebra k E} (hbB : Statement.mapToExtension K base ≤ B) (Q : Ideal B) (hQ : Q.IsPrime) :
    ∃ R ∈ X, LiesOverPoint K B Q R := by
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hSl := isLocalSubalgebra_locE_comap_val K hQ
  have hle : base ≤ (locE B Q).comap (K.val : K →ₐ[k] E) := fun x hx =>
    (Subalgebra.mem_comap _ _ _).2 (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q (hbB ⟨x, hx, rfl⟩))
  obtain ⟨R1, ⟨hR1sp, hdom1⟩, -⟩ := hBase.centre hSl hle
  obtain ⟨W, hWm', hVW⟩ := hWm
  have hR1W : R1 ∈ W := hVW.1 (hbV hR1sp)
  obtain ⟨J, -, -, hWJ, -⟩ := hWm'
  rw [hWJ] at hR1W
  obtain ⟨R₀, hR₀X, -, -, -, -, -, -, hdom₀⟩ := hR1W
  exact ⟨R₀, hR₀X, liesOver_of_dominates_locE_comap K ⟨hdom₀.1.trans hdom1.1, hdom₀.2.trans hdom1.2⟩⟩

theorem idealStalkE_subset_spanIn_idealOnChart [Desingularization.PerfectBaseField k] {Yi : Model k K} (hWv : IsNormalVariety Yi) {c : IdealSheaf k K} (hcI : IsCoherentIdeal Yi c)
    {B : Subalgebra k E} (hEt : ∀ Q0 : Ideal B, Q0.IsPrime → ∃ R0 ∈ Yi, LiesOverPoint K B Q0 R0)
    (Q : Ideal B) (hQ : Q.IsPrime) (R : Subalgebra k K) (hR : R ∈ Yi) (hlo : LiesOverPoint K B Q R) :
    idealStalkE K c R ⊆ spanIn (locE B Q) (idealOnChart K Yi c B) := by
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hYo : IsOpenSubspace Yi Yi := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hWv hR⟩
  have hYW : IsOpenSubspace Yi Yi := hYo

  have hdata : ∀ Q0 : Ideal B, Q0.IsPrime → ∀ R0 ∈ Yi, LiesOverPoint K B Q0 R0 → ∀ A0 : Subalgebra k K, IsAffineChart A0 →
      R0 ∈ spec A0 → spec A0 ⊆ Yi → ∀ S0 : Set K, (∀ R' ∈ spec A0, c R' = spanIn R' S0) → S0 ⊆ A0 →
      ∃ f : B, f ∉ Q0 ∧ (∀ x ∈ A0, (x : E) ∈ awayE B f) ∧
        ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' →
          spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
            spanIn (locE B Q') ((fun x : K => (x : E)) '' S0) := by
    intro Q0 hQ0 R0 hR0 hlo0 A0 hA0 hRA0 hA0Y S0 hS0 hS0A
    obtain ⟨T, hT⟩ := hA0.1
    have hTsub : ((fun x : K => (x : E)) '' (T : Set K)) ⊆ (locE B Q0 : Set E) := by
      rintro _ ⟨t, ht, rfl⟩
      have htA : t ∈ A0 := hT ▸ Algebra.subset_adjoin ht
      exact hlo0.1 ⟨t, ChartGradings.le_of_mem_spec hRA0 htA, rfl⟩
    obtain ⟨f, hfB, hfU, hTf⟩ := hBase.spread (A := B) (R := locE B Q0) ⟨Q0, hQ0, rfl⟩
      ((T.finite_toSet).image _) hTsub
    let fB : B := ⟨f, hfB⟩
    have hfQ0 : fB ∉ Q0 := not_mem_of_isUnit_locAt hQ0 hfU
    have hAaway : ∀ x ∈ A0, (x : E) ∈ awayE B f := by
      intro x hx
      rw [← hT] at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hTf ⟨x, hx, rfl⟩
      | algebraMap r =>
        have : ((algebraMap k K r : K) : E) = algebraMap k E r := rfl
        rw [this]; exact (awayE B f).algebraMap_mem r
      | add x y _ _ hx hy => simpa using add_mem hx hy
      | mul x y _ _ hx hy => simpa using mul_mem hx hy
    refine ⟨fB, hfQ0, hAaway, ?_⟩
    intro Q' hQ' hfQ'
    have hawayQ' : awayE B f ≤ locE B Q' := by
      unfold awayE
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q' hx
      · rw [Set.mem_singleton_iff.1 hx]
        exact Algebra.subset_adjoin (Or.inr ⟨fB, hfQ', rfl⟩)
    have hS'l := isLocalSubalgebra_locE_comap_val K hQ'
    have hAS' : A0 ≤ (locE B Q').comap (K.val : K →ₐ[k] E) :=
      fun x hx => (Subalgebra.mem_comap _ _ _).2 (hawayQ' (hAaway x hx))
    obtain ⟨R'', ⟨hR''A, hdom''⟩, -⟩ := hBase.centre hS'l hAS'
    have hlo'' : LiesOverPoint K B Q' R'' := liesOver_of_dominates_locE_comap K hdom''
    have hR''Y : R'' ∈ Yi := hA0Y hR''A
    apply Set.Subset.antisymm
    · refine spanIn_subset_spanIn_of_le le_rfl ?_
      rintro _ ⟨g, ⟨R', hR', hlo', hg⟩, rfl⟩
      have e' : R' = R'' := liesOver_unique_of_isVariety K hWv hYW.1 hQ' hR' hR''Y hlo' hlo''
      rw [e', hS0 R'' hR''A] at hg
      exact spanIn_subset_spanIn_of_le hlo''.1 (subset_spanIn _ _) (coe_mem_spanIn_toE_image K hg)
    · refine spanIn_subset_spanIn_of_le le_rfl ?_
      rintro _ ⟨s0, hs0, rfl⟩
      refine subset_spanIn _ _ ⟨s0, ⟨R'', hR''Y, hlo'', ?_⟩, rfl⟩
      rw [hS0 R'' hR''A]; exact subset_spanIn _ _ hs0

  have hall : ∀ Q0 : Ideal B, Q0.IsPrime → ∃ f : B, f ∉ Q0 ∧ ∃ S0 : Set K, ∀ Q' : Ideal B, Q'.IsPrime → f ∉ Q' →
      spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
        spanIn (locE B Q') ((fun x : K => (x : E)) '' S0) := by
    intro Q0 hQ0
    obtain ⟨R0, hR0, hlo0⟩ := hEt Q0 hQ0
    obtain ⟨A0, hA0, hRA0, hA0Y⟩ := hYo.2 R0 hR0
    obtain ⟨S0, -, hS0A, -, hS0⟩ := hcI A0 hA0 hA0Y
    obtain ⟨f, hf, -, hfe⟩ := hdata Q0 hQ0 R0 hR0 hlo0 A0 hA0 hRA0 hA0Y S0 hS0 hS0A
    exact ⟨f, hf, S0, hfe⟩
  choose! gf hgf gS hgS using hall

  have htop : Ideal.span (Set.range (fun Q0 : {Q0 : Ideal B // Q0.IsPrime} => gf Q0.1)) = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hgf M hM.isPrime (hle (Ideal.subset_span ⟨⟨M, hM.isPrime⟩, rfl⟩))
  have h1mem : (1 : B) ∈ Ideal.span (Set.range (fun Q0 : {Q0 : Ideal B // Q0.IsPrime} => gf Q0.1)) := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨T0, hT0sub, hT0⟩ := Submodule.mem_span_finite_of_mem_span h1mem
  have hcov : ∀ Q' : Ideal B, Q'.IsPrime → ∃ t ∈ T0, t ∉ Q' := by
    intro Q' hQ'
    by_contra hno
    push Not at hno
    have hle : Ideal.span (T0 : Set B) ≤ Q' := Ideal.span_le.2 (fun t ht => hno t ht)
    exact hQ'.ne_top ((Ideal.eq_top_iff_one _).2 (hle hT0))
  have hTdata : ∀ t ∈ T0, ∃ St : Set K, ∀ Q' : Ideal B, Q'.IsPrime → t ∉ Q' →
      spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) =
        spanIn (locE B Q') ((fun x : K => (x : E)) '' St) := by
    intro t ht
    obtain ⟨⟨Q0, hQ0⟩, rfl⟩ := hT0sub ht
    exact ⟨gS Q0, hgS Q0 hQ0⟩

  obtain ⟨A, hA, hRA, hAY⟩ := hYo.2 R hR
  obtain ⟨S, -, hSA, -, hS⟩ := hcI A hA hAY
  obtain ⟨fQ, hfQ, hAaway, hfQe⟩ := hdata Q hQ R hR hlo A hA hRA hAY S hS hSA
  have hs_main : ∀ s ∈ S, (s : E) ∈ spanIn (locE B Q) (idealOnChart K Yi c B) := by
    intro s hs
    have hsIS : ∀ Q' : Ideal B, Q'.IsPrime → fQ ∉ Q' →
        (s : E) ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) := by
      intro Q' hQ' hf'
      rw [hfQe Q' hQ' hf']
      exact subset_spanIn _ _ ⟨s, hs, rfl⟩
    have hn : ∀ t ∈ T0, ∃ nt : ℕ, ∀ Q' : Ideal B, Q'.IsPrime → t ∉ Q' →
        (fQ : E) ^ nt * s ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}) := by
      intro t ht
      obtain ⟨St, hSt⟩ := hTdata t ht
      obtain ⟨nt, hnt⟩ := exists_pow_mul_mem_spanIn_of_forall_prime (B := B) (g := fQ * t) (T := (fun x : K => (x : E)) '' St) (s := (s : E)) (fun P' hP' hgP => by
        have hfP : fQ ∉ P' := fun h => hgP (P'.mul_mem_right t h)
        have htP : t ∉ P' := fun h => hgP (P'.mul_mem_left fQ h)
        have h1 := hsIS P' hP' hfP
        rw [hSt P' hP' htP] at h1
        obtain ⟨b, hbB, hbU, hb⟩ := (hBase.span_loc (Localizations.isLocalizationOf_localizationAt hP')).1 h1
        exact ⟨⟨b, hbB⟩, not_mem_of_isUnit_locAt hP' hbU, hb⟩)
      refine ⟨nt, fun Q' hQ' htQ' => ?_⟩
      rw [hSt Q' hQ' htQ']
      have htU : IsUnitIn (locE B Q') ((t : E) ^ nt) := CoarseIdeal.isUnitIn_pow (isUnitIn_localizationAt htQ') nt
      obtain ⟨-, ht0, hti⟩ := htU
      have h2 : ((fQ * t : B) : E) ^ nt * s ∈ spanIn (locE B Q') ((fun x : K => (x : E)) '' St) :=
        spanIn_subset_spanIn_of_le (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q') (subset_spanIn _ _) hnt
      have e : (fQ : E) ^ nt * s = ((t : E) ^ nt)⁻¹ * (((fQ * t : B) : E) ^ nt * s) := by
        rw [eq_inv_mul_iff_mul_eq₀ ht0, Subalgebra.coe_mul, mul_pow]
        ring
      rw [e]
      have h3 := Submodule.smul_mem (Submodule.span (locE B Q') ((fun x : K => (x : E)) '' St))
        (⟨((t : E) ^ nt)⁻¹, hti⟩ : locE B Q') h2
      rw [Subalgebra.smul_def, smul_eq_mul] at h3
      exact h3
    choose! nt hnt using hn
    obtain ⟨m0, hm0⟩ := (hBase.mem_away (A := B) fQ.2 (coe_ne_zero_of_not_mem hfQ)).1 (hAaway s (hSA hs))
    have hbB : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s ∈ B := by
      have e : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s = (fQ : E) ^ (∑ t ∈ T0, nt t) * ((fQ : E) ^ m0 * s) := by
        rw [pow_add]; ring
      rw [e]
      exact mul_mem (pow_mem fQ.2 _) hm0
    have hbI : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s ∈ idealOnChart K Yi c B := by
      refine ⟨hbB, fun Q' hQ' => ?_⟩
      obtain ⟨t, ht, htQ'⟩ := hcov Q' hQ'
      have hle : nt t ≤ m0 + ∑ t ∈ T0, nt t :=
        le_trans (Finset.single_le_sum (f := nt) (fun _ _ => Nat.zero_le _) ht) (Nat.le_add_left _ _)
      have e : (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s =
          (fQ : E) ^ (m0 + ∑ t ∈ T0, nt t - nt t) * ((fQ : E) ^ nt t * s) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [e]
      have h3 := Submodule.smul_mem
        (Submodule.span (locE B Q') ((fun x : K => (x : E)) '' {f | ∃ R' ∈ Yi, LiesOverPoint K B Q' R' ∧ f ∈ c R'}))
        (⟨(fQ : E) ^ (m0 + ∑ t ∈ T0, nt t - nt t), pow_mem (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B Q' fQ.2) _⟩ : locE B Q')
        (hnt t ht Q' hQ' htQ')
      rw [Subalgebra.smul_def, smul_eq_mul] at h3
      exact h3
    have hfU : IsUnitIn (locE B Q) ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t)) := CoarseIdeal.isUnitIn_pow (isUnitIn_localizationAt hfQ) _
    obtain ⟨-, hf0, hfi⟩ := hfU
    have e : (s : E) = ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t))⁻¹ * ((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t) * s) := by
      rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]
    rw [e]
    have h3 := Submodule.smul_mem (Submodule.span (locE B Q) (idealOnChart K Yi c B))
      (⟨((fQ : E) ^ (m0 + ∑ t ∈ T0, nt t))⁻¹, hfi⟩ : locE B Q) (subset_spanIn _ _ hbI)
    rw [Subalgebra.smul_def, smul_eq_mul] at h3
    exact h3
  rintro _ ⟨f, hf, rfl⟩
  rw [hS R hRA] at hf
  have h2 : spanIn (Statement.mapToExtension K R) ((fun x : K => (x : E)) '' S) ⊆ spanIn (locE B Q) (idealOnChart K Yi c B) :=
    spanIn_subset_spanIn_of_le hlo.1 (by rintro _ ⟨s, hs, rfl⟩; exact hs_main s hs)
  exact h2 (coe_mem_spanIn_toE_image K hf)

theorem spanIn_idealOnChart_eq_spanIn_idealStalkE [Desingularization.PerfectBaseField k] {X : Model k K} (hXv : IsNormalVariety X) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π)
    {B : Subalgebra k E} (hEt : ∀ Q0 : Ideal B, Q0.IsPrime → ∃ R0 ∈ X, LiesOverPoint K B Q0 R0)
    (Q : Ideal B) (hQ : Q.IsPrime) (R : Subalgebra k K) (hR : R ∈ X) (hlo : LiesOverPoint K B Q R) :
    spanIn (locE B Q) (idealOnChart K X π B) = spanIn (locE B Q) (idealStalkE K π R) := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 (fun b hb => ?_)
    have h1 := hb.2 Q hQ
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨f, ⟨R', hR', hlo', hf⟩, rfl⟩
    have e : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ hR' hR hlo' hlo
    rw [e] at hf
    exact Submodule.subset_span ⟨f, hf, rfl⟩
  · exact Submodule.span_le.2 (idealStalkE_subset_spanIn_idealOnChart K hXv hπ hEt Q hQ R hR hlo)

def algEquivRestrictHom (φ : E ≃ₐ[K] E) {B C : Subalgebra k E} (hBC : ∀ b ∈ B, φ b ∈ C) : B →+* C where
  toFun x := ⟨φ (x : E), hBC x x.2⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ (x : E) (y : E))
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (x : E) (y : E))

theorem apply_mem_locE_of_comap (φ : E ≃ₐ[K] E) {B C : Subalgebra k E} (hBC : ∀ b ∈ B, φ b ∈ C) {Q₂ : Ideal C}
    (hQ₂ : Q₂.IsPrime) {y : E} (hy : y ∈ locE B (Q₂.comap (algEquivRestrictHom K φ hBC))) : φ y ∈ locE C Q₂ := by
  have hle : (locE B (Q₂.comap (algEquivRestrictHom K φ hBC))).map (φ.toAlgHom.restrictScalars k) ≤ locE C Q₂ := by
    unfold locE localizationAt
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨z, hz | ⟨b, hb, rfl⟩, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (hBC z hz))
    · have hb' : algEquivRestrictHom K φ hBC b ∉ Q₂ := hb
      show φ ((b : E)⁻¹) ∈ _
      rw [map_inv₀]
      exact Algebra.subset_adjoin (Or.inr ⟨algEquivRestrictHom K φ hBC b, hb', rfl⟩)
  exact hle ⟨y, hy, rfl⟩

theorem algEquiv_apply_eq_of_mem_toE (φ : E ≃ₐ[K] E) {R : Subalgebra k K} {x : E} (hx : x ∈ Statement.mapToExtension K R) : φ x = x := by
  obtain ⟨r, -, rfl⟩ := hx
  exact φ.commutes r

theorem liesOver_of_comap_algEquiv (φ : E ≃ₐ[K] E) {B C : Subalgebra k E} (hBC : ∀ b ∈ B, φ b ∈ C) {Q₂ : Ideal C}
    (hQ₂ : Q₂.IsPrime) {R : Subalgebra k K} (hlo : LiesOverPoint K B (Q₂.comap (algEquivRestrictHom K φ hBC)) R) :
    LiesOverPoint K C Q₂ R := by
  have hQ' : (Q₂.comap (algEquivRestrictHom K φ hBC)).IsPrime := Ideal.comap_isPrime _ _
  have h1 : Statement.mapToExtension K R ≤ locE C Q₂ := fun x hx => by
    rw [← algEquiv_apply_eq_of_mem_toE K φ hx]; exact apply_mem_locE_of_comap K φ hBC hQ₂ (hlo.1 hx)
  refine ⟨h1, ?_⟩
  intro x hx
  obtain ⟨hx1, hx2⟩ := hlo.2 hx
  refine ⟨h1 hx.1, fun hU => hx2 ?_⟩
  obtain ⟨a, haB, b, hbB, hbU, hxab⟩ := (Localizations.isLocalizationOf_localizationAt hQ').2 x hx1
  have hbQ : (⟨b, hbB⟩ : B) ∉ Q₂.comap (algEquivRestrictHom K φ hBC) := not_mem_of_isUnit_locAt hQ' hbU
  have hφbU : IsUnitIn (locE C Q₂) (φ b) := isUnitIn_localizationAt (b := algEquivRestrictHom K φ hBC ⟨b, hbB⟩) hbQ
  have hb0 : b ≠ 0 := hbU.2.1
  have hφx : φ x = x := algEquiv_apply_eq_of_mem_toE K φ hx.1
  have hφa : φ a = x * φ b := by
    have : a = x * b := by rw [hxab, div_mul_cancel₀ _ hb0]
    rw [this, map_mul, hφx]
  have hφaU : IsUnitIn (locE C Q₂) (φ a) := by
    rw [hφa]
    refine ⟨mul_mem hU.1 hφbU.1, mul_ne_zero hU.2.1 hφbU.2.1, ?_⟩
    rw [mul_inv]; exact mul_mem hU.2.2 hφbU.2.2
  have haQ : (⟨a, haB⟩ : B) ∉ Q₂.comap (algEquivRestrictHom K φ hBC) := fun h => not_mem_of_isUnit_locAt (c := algEquivRestrictHom K φ hBC ⟨a, haB⟩) hQ₂ hφaU h
  have haU : IsUnitIn (locE B (Q₂.comap (algEquivRestrictHom K φ hBC))) a := isUnitIn_localizationAt (b := ⟨a, haB⟩) haQ
  refine ⟨hx1, hU.2.1, ?_⟩
  rw [hxab, inv_div, div_eq_mul_inv]
  exact mul_mem (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt B _ hbB) haU.2.2

theorem apply_mem_spanIn_locE_image (φ : E ≃ₐ[K] E) {B C : Subalgebra k E} (hBC : ∀ b ∈ B, φ b ∈ C) {Q₂ : Ideal C}
    (hQ₂ : Q₂.IsPrime) {S : Set E} {y : E} (hy : y ∈ spanIn (locE B (Q₂.comap (algEquivRestrictHom K φ hBC))) S) :
    φ y ∈ spanIn (locE C Q₂) (φ '' S) := by
  refine Submodule.span_induction (p := fun y _ => φ y ∈ spanIn (locE C Q₂) (φ '' S)) ?_ ?_ ?_ ?_ hy
  · intro x hx; exact Submodule.subset_span ⟨x, hx, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x z _ _ hx hz; rw [map_add]; exact Submodule.add_mem _ hx hz
  · intro r x _ hx
    have hr : φ (r : E) ∈ locE C Q₂ := apply_mem_locE_of_comap K φ hBC hQ₂ r.2
    have : φ (r • x) = (⟨φ (r : E), hr⟩ : locE C Q₂) • φ x := map_mul φ (r : E) x
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem spanIn_image_idealOnChart_eq_idealStalkE [Desingularization.PerfectBaseField k] {X : Model k K} (hXv : IsNormalVariety X) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π)
    (φ : E ≃ₐ[K] E) {B C : Subalgebra k E} (hBC : ∀ b ∈ B, φ b ∈ C)
    (hEt : ∀ Q0 : Ideal B, Q0.IsPrime → ∃ R0 ∈ X, LiesOverPoint K B Q0 R0)
    (Q₂ : Ideal C) (hQ₂ : Q₂.IsPrime) (R : Subalgebra k K) (hR : R ∈ X) (hlo : LiesOverPoint K C Q₂ R) :
    spanIn (locE C Q₂) (φ '' idealOnChart K X π B) = spanIn (locE C Q₂) (idealStalkE K π R) := by
  have hQ' : (Q₂.comap (algEquivRestrictHom K φ hBC)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨R', hR', hlo'⟩ := hEt _ hQ'
  have hloC := liesOver_of_comap_algEquiv K φ hBC hQ₂ hlo'
  have e : R' = R := liesOver_unique_of_isVariety K hXv subset_rfl hQ₂ hR' hR hloC hlo
  subst e
  have hst := spanIn_idealOnChart_eq_spanIn_idealStalkE K hXv hπ hEt _ hQ' R' hR' hlo'
  have hfix : ∀ z ∈ idealStalkE K π R', φ z = z := by
    rintro _ ⟨f, -, rfl⟩; exact φ.commutes f
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : y ∈ spanIn (locE B (Q₂.comap (algEquivRestrictHom K φ hBC))) (idealStalkE K π R') := hst ▸ Submodule.subset_span hy
    have h2 := apply_mem_spanIn_locE_image K φ hBC hQ₂ h1
    have h3 : φ '' idealStalkE K π R' = idealStalkE K π R' := by
      ext z; constructor
      · rintro ⟨z', hz', rfl⟩; rw [hfix z' hz']; exact hz'
      · intro hz; exact ⟨z, hz, hfix z hz⟩
    rwa [h3] at h2
  · refine Submodule.span_le.2 ?_
    intro z hz
    have h1 : z ∈ spanIn (locE B (Q₂.comap (algEquivRestrictHom K φ hBC))) (idealOnChart K X π B) := hst.symm ▸ Submodule.subset_span hz
    have h2 := apply_mem_spanIn_locE_image K φ hBC hQ₂ h1
    rwa [hfix z hz] at h2

end

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem pullbackIdealsAgree (Good : CoverGoodness k E) : PullbackIdealsAgree Good := by
  intro hk hc hE K halg F X π V Y CS hcov c c' σ C eC eC'
  haveI := hk
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.instPerfectBaseFieldOfIsAlgClosed k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hXv := hcov.2.1
  have hπ := hcov.2.2.1
  have hWm := hcov.2.2.2.1
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hEtA := exists_liesOver_of_toE_le K hWm (hcp c).2.1 (hcp c).2.2.1.1
  have hEtA' := exists_liesOver_of_toE_le K hWm (hcp c').2.1 (hcp c').2.2.1.1
  have hEtC := exists_liesOver_of_toE_le K hWm (hcp c).2.1 ((hcp c).2.2.1.1.trans eC.1)
  have hAC : ∀ b ∈ CS.admissibleCover c, (AlgEquiv.refl : E ≃ₐ[K] E) b ∈ C := fun b hb => eC.1 hb
  have hA'C : ∀ b ∈ CS.admissibleCover c', σ b ∈ C := fun b hb => eC'.1 ⟨b, hb, rfl⟩
  have hloc : ∀ (Q₂ : Ideal C), Q₂.IsPrime →
      spanIn (locE C Q₂) (idealOnChart K X π (CS.admissibleCover c)) = spanIn (locE C Q₂) (σ '' idealOnChart K X π (CS.admissibleCover c')) := by
    intro Q₂ hQ₂
    obtain ⟨R, hR, hlo⟩ := hEtC Q₂ hQ₂
    have h1 := spanIn_image_idealOnChart_eq_idealStalkE K hXv hπ AlgEquiv.refl hAC (fun Q0 hQ0 => hEtA Q0 hQ0) Q₂ hQ₂ R hR hlo
    have h2 := spanIn_image_idealOnChart_eq_idealStalkE K hXv hπ σ hA'C (fun Q0 hQ0 => hEtA' Q0 hQ0) Q₂ hQ₂ R hR hlo
    rw [AlgEquiv.coe_refl, Set.image_id] at h1
    rw [h1, h2]
  ext x
  rw [hBase.span_local, hBase.span_local]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    have := h _ ⟨p, hp, rfl⟩
    rwa [show localizationAt C p = locE C p from rfl, hloc p hp] at this
  · rintro h _ ⟨p, hp, rfl⟩
    have := h _ ⟨p, hp, rfl⟩
    rwa [show localizationAt C p = locE C p from rfl, ← hloc p hp] at this

theorem tangentBasesCompatible (Good : CoverGoodness k E) : TangentBasesCompatible Good := tangentBasesCompatible_of_pullbackIdealsAgree Good (pullbackIdealsAgree Good)

theorem initialStageZigzagOverFibreJoin_holds (Good : CoverGoodness k E) : InitialStageZigzagOverFibreJoin Good := initialStageZigzagOverFibreJoin_of_pullbackIdealsAgree Good (pullbackIdealsAgree Good)

theorem initialStageSystemExists_of_initialStageDerivationsLift_initialStageLiftsAtDivisorialValuations (Good : CoverGoodness k E) (hPin : InitialStageDerivationsLift Good) (hPg : InitialStageLiftsAtDivisorialValuations Good) : InitialStageSystemExists Good :=
  initialStageSystemExists_of_pullbackIdealsAgree Good (pullbackIdealsAgree Good) hPin hPg

end Foliation.AllRanks.Global.Stages
