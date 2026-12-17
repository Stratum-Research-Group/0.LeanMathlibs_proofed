import Foliation.AllRanks.Global.Stages.LocalizedSpans
import Foliation.AllRanks.Global.Stages.ZigzagRingCoreStatement
import Foliation.AllRanks.Global.Stages.ZigzagNextAssembly
import Foliation.AllRanks.Global.Stages.RootChartEtaleBaseChangeProof
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.RootChartNormalFiniteType
import Foliation.AllRanks.Global.Stages.IdealDescentAutomorphisms
import Foliation.AllRanks.Global.Stages.ChartIdealDescentProof
import Foliation.AllRanks.Global.Stages.BasicOpenLocalization
import Foliation.AllRanks.Global.Stages.TwistedChartLemmas
import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPointConstruction
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.InitialChartsEtaleOffZ

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mul_not_mem_idealSet'' {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {a b : E} (ha : a ∈ B) (hb : b ∈ B)
    (ha' : a ∉ idealSet Q) (hb' : b ∉ idealSet Q) : a * b ∉ idealSet Q :=
  InitialZigzag.mul_not_mem_idealSet hQ ha hb ha' hb'

theorem ne_zero_of_not_mem_idealSet'' {B : Subalgebra k E} {Q : Ideal B} {a : E} (ha : a ∉ idealSet Q) : a ≠ 0 :=
  InitialZigzag.ne_zero_of_not_mem_idealSet ha

theorem inv_mem_awayE_of_dvd {B : Subalgebra k E} {a c h : E} (ha : a ∈ B) (hc : c ∈ B) (hh : h = c * a) (h0 : h ≠ 0) :
    a⁻¹ ∈ awayE B h := by
  have hc0 : c ≠ 0 := by rintro rfl; exact h0 (by rw [hh, zero_mul])
  have heq : a⁻¹ = c * h⁻¹ := by
    rw [hh, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [heq]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hc)) (Algebra.subset_adjoin (Or.inr rfl))

theorem isIntegral_of_pow_mem {Lo : Subalgebra k E} {x : E} {e : ℕ} (he : 0 < e) (hx : x ^ e ∈ Lo) :
    IsIntegral Lo x :=
  IsIntegral.of_pow he (isIntegral_algebraMap (R := Lo) (A := E) (x := (⟨x ^ e, hx⟩ : Lo)))

theorem spanIn_spanIn {R : Subalgebra k E} (S : Set E) : spanIn R (spanIn R S) = spanIn R S :=
  IdealDescent.spanIn_spanIn le_rfl S

theorem exists_ideal_spanIn_eq_idealSet {B : Subalgebra k E} {S : Set E} (hS : S ⊆ B) : ∃ I : Ideal B, spanIn B S = idealSet I :=
  ⟨_, (IdealDescent.idealSet_span_eq_spanIn hS).symm⟩

private theorem one_not_mem_pset {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (1 : E) ∉ idealSet Q := by
  rintro ⟨y, hy, hy1⟩
  have h1 : y = 1 := Subtype.ext hy1
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr (h1 ▸ hy))

private theorem etaleAt_of_etaleSub {A C : Subalgebra k E} {P : Set E} (h1 : (1 : E) ∉ P) (h : IsEtaleOver A C) :
    IsEtaleOverAt A C P :=
  ⟨h.1, 1, C.one_mem, h1, by rw [awayE_one]; exact h⟩

private theorem spanIn_le_of_subset {B : Subalgebra k E} {S : Set E} (hS : S ⊆ B) : spanIn B S ⊆ B := by
  intro x hx
  rw [← IdealDescent.idealSet_span_eq_spanIn hS] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

private theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k E} {S S' : Set E} (h : S ⊆ spanIn R S') :
    spanIn R S ⊆ spanIn R S' :=
  Submodule.span_le.mpr h

private theorem div_mem_of_forall_mem_spanIn {R L : Subalgebra k E} (hRL : R ≤ L) {S : Set E} {p : E}
    (hS : ∀ x ∈ S, x / p ∈ L) : ∀ x ∈ spanIn R S, x / p ∈ L := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => simp
  | add y z _ _ hy hz => rw [add_div]; exact L.add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact L.mul_mem (hRL r.2) hy

private theorem isIntegral_of_subalgebra_le {S T : Subalgebra k E} (h : S ≤ T) {x : E} (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

private theorem pset_comap_inclusion {Lo R : Subalgebra k E} {mLo : Ideal Lo} (h : R ≤ Lo) :
    idealSet (mLo.comap (Subalgebra.inclusion h).toRingHom) = (R : Set E) ∩ idealSet mLo := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, Subalgebra.inclusion h y, hy, rfl⟩
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨⟨y, hx⟩, hy, rfl⟩

private theorem rootChart_le_of_integrallyClosed {B L : Subalgebra k E} {J : Set E} {ph s : E} (hBL : B ≤ L)
    (hJ : ∀ x ∈ J, x / ph ∈ L) (hic : ∀ x : E, IsIntegral L x → x ∈ L) : rootChart B J ph s ≤ L := by
  intro x hx
  rw [mem_rootChart_iff] at hx
  refine hic x (isIntegral_of_subalgebra_le ?_ hx.1)
  refine Algebra.adjoin_le (Set.union_subset hBL ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact hJ y hy

private theorem image_eq_self_of_forall_fixed {K : IntermediateField k E} (τ : E ≃ₐ[K] E) {s : Set E} (h : ∀ x ∈ s, τ x = x) :
    τ '' s = s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [h x hx]
  · intro hy
    exact ⟨y, hy, h y hy⟩

private theorem prod_not_mem_pset {D : Subalgebra k E} {Q : Ideal D} (hQ : Q.IsPrime) (s : Finset E) :
    (∀ x ∈ s, x ∈ D) → (∀ x ∈ s, x ∉ idealSet Q) → (∏ x ∈ s, x) ∉ idealSet Q ∧ (∏ x ∈ s, x) ∈ D := by
  classical
  refine Finset.induction_on s (fun _ _ => by rw [Finset.prod_empty]; exact ⟨one_not_mem_pset hQ, D.one_mem⟩) ?_
  intro a s ha ih hs hn
  rw [Finset.prod_insert ha]
  have ih' := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) (fun x hx => hn x (Finset.mem_insert_of_mem hx))
  exact ⟨mul_not_mem_idealSet'' hQ (hs a (Finset.mem_insert_self a s)) ih'.2 (hn a (Finset.mem_insert_self a s)) ih'.1,
    D.mul_mem (hs a (Finset.mem_insert_self a s)) ih'.2⟩

private theorem exists_common_awayE_of_etaleAt {B'' C D : Subalgebra k E} {Q'' : Ideal B''} (hQ'' : Q''.IsPrime) (hCfg : C.FG)
    (hDfg : D.FG) (hCB : C ≤ B'') (hDB : D ≤ B'') (hEtC : IsEtaleOverAt C B'' (idealSet Q''))
    (hEtD : IsEtaleOverAt D B'' (idealSet Q'')) {jC jD : Set E} (hjC : jC ⊆ C) (hjD : jD ⊆ D)
    (hgl : spanIn (locE B'' Q'') jC = spanIn (locE B'' Q'') jD) {a : E} (ha : a ∈ B'') (haQ : a ∉ idealSet Q'') :
    ∃ H c : E, H ∈ B'' ∧ c ∈ B'' ∧ H ∉ idealSet Q'' ∧ H = c * a ∧ IsEtaleOver C (awayE B'' H) ∧
      IsEtaleOver D (awayE B'' H) ∧ spanIn (awayE B'' H) jC = spanIn (awayE B'' H) jD := by
  obtain ⟨_, g1, hg1, hg1Q, hE1⟩ := hEtC
  obtain ⟨_, g2, hg2, hg2Q, hE2⟩ := hEtD
  obtain ⟨T, hTj, hT⟩ := exists_finset_spanIn_eq hCfg jC hjC
  obtain ⟨T', hT'j, hT'⟩ := exists_finset_spanIn_eq hDfg jD hjD
  obtain ⟨h3, hh3, hh3Q, hT3⟩ := exists_spanIn_awayE_of_spanIn_locE_finset hQ'' jD T (fun x hx => by
    have hx' : x ∈ spanIn (locE B'' Q'') jC := Submodule.subset_span (hTj hx)
    rwa [hgl] at hx')
  obtain ⟨h4, hh4, hh4Q, hT4⟩ := exists_spanIn_awayE_of_spanIn_locE_finset hQ'' jC T' (fun x hx => by
    have hx' : x ∈ spanIn (locE B'' Q'') jD := Submodule.subset_span (hT'j hx)
    rwa [← hgl] at hx')
  have n1 := ne_zero_of_not_mem_idealSet'' hg1Q
  have n2 := ne_zero_of_not_mem_idealSet'' hg2Q
  have n3 := ne_zero_of_not_mem_idealSet'' hh3Q
  have n4 := ne_zero_of_not_mem_idealSet'' hh4Q
  have na := ne_zero_of_not_mem_idealSet'' haQ
  refine ⟨g1 * g2 * h3 * h4 * a, g1 * g2 * h3 * h4, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact B''.mul_mem (B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hg2) hh3) hh4) ha
  · exact B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hg2) hh3) hh4
  · exact mul_not_mem_idealSet'' hQ'' (B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hg2) hh3) hh4) ha
      (mul_not_mem_idealSet'' hQ'' (B''.mul_mem (B''.mul_mem hg1 hg2) hh3) hh4
        (mul_not_mem_idealSet'' hQ'' (B''.mul_mem hg1 hg2) hh3 (mul_not_mem_idealSet'' hQ'' hg1 hg2 hg1Q hg2Q) hh3Q) hh4Q) haQ
  · have e1 : g1 * g2 * h3 * h4 * a = g1 * (g2 * h3 * h4 * a) := by ring
    rw [e1]
    exact isEtaleOver_awayE_mul hg1 (B''.mul_mem (B''.mul_mem (B''.mul_mem hg2 hh3) hh4) ha) n1
      (by simp [n2, n3, n4, na]) hE1
  · have e2 : g1 * g2 * h3 * h4 * a = g2 * (g1 * h3 * h4 * a) := by ring
    rw [e2]
    exact isEtaleOver_awayE_mul hg2 (B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hh3) hh4) ha) n2
      (by simp [n1, n3, n4, na]) hE2
  · set H := g1 * g2 * h3 * h4 * a with hH
    have hBR : B'' ≤ awayE B'' H := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have h3R : awayE B'' h3 ≤ awayE B'' H := by
      have e3 : H = h3 * (g1 * g2 * h4 * a) := by rw [hH]; ring
      rw [e3]
      exact awayE_le_awayE_mul hh3 (B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hg2) hh4) ha) n3 (by simp [n1, n2, n4, na])
    have h4R : awayE B'' h4 ≤ awayE B'' H := by
      have e4 : H = h4 * (g1 * g2 * h3 * a) := by rw [hH]; ring
      rw [e4]
      exact awayE_le_awayE_mul hh4 (B''.mul_mem (B''.mul_mem (B''.mul_mem hg1 hg2) hh3) ha) n4 (by simp [n1, n2, n3, na])
    apply Set.Subset.antisymm
    · rw [hT _ (hCB.trans hBR)]
      exact spanIn_subset_spanIn_of_subset (fun y hy => spanIn_mono_ring' h3R jD (hT3 y hy))
    · rw [hT' _ (hDB.trans hBR)]
      exact spanIn_subset_spanIn_of_subset (fun y hy => spanIn_mono_ring' h4R jC (hT4 y hy))

private theorem exists_etaleSub_containing_roots_of_units [CharZero k] (hE : IsAlgClosed E) {Lo : Subalgebra k E} {mLo : Ideal Lo}
    (hmLo : mLo.IsPrime) (hunit : ∀ x ∈ Lo, x ∉ idealSet mLo → x⁻¹ ∈ Lo) (hic : ∀ x : E, IsIntegral Lo x → x ∈ Lo)
    {Y : Subalgebra k E} (hYn : IsNormalDomE Y) (hYLo : Y ≤ Lo) {e : ℕ} (he : 0 < e) (U : Finset Y)
    (hU : ∀ u ∈ U, u ∉ mLo.comap (Subalgebra.inclusion hYLo).toRingHom) :
    ∃ (B2 : Subalgebra k E) (hB2Lo : B2 ≤ Lo), Y ≤ B2 ∧ IsEtaleOver Y B2 ∧ IsNormalDomE B2 ∧
      ∀ u ∈ U, ∃ r ∈ B2, r ^ e = (u : E) := by
  classical
  haveI := hE
  set U' : Finset E := U.image (fun u : Y => (u : E)) with hU'
  have hU'Y : ∀ x ∈ U', x ∈ Y := by
    intro x hx
    rw [hU', Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    exact u.2
  have hU'M : ∀ x ∈ U', x ∉ idealSet mLo := by
    intro x hx hxM
    rw [hU', Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    apply hU u hu
    have : (u : E) ∈ idealSet (mLo.comap (Subalgebra.inclusion hYLo).toRingHom) := by
      rw [pset_comap_inclusion]; exact ⟨u.2, hxM⟩
    exact (mem_idealSet_iff _ u).mp this
  obtain ⟨hu0M, hu0Lo⟩ := prod_not_mem_pset hmLo U' (fun x hx => hYLo (hU'Y x hx)) hU'M
  have hu0Y : (∏ x ∈ U', x) ∈ Y := Subalgebra.prod_mem _ hU'Y
  have hu00 : (∏ x ∈ U', x) ≠ 0 := ne_zero_of_not_mem_idealSet'' hu0M
  set u0 := ∏ x ∈ U', x with hu0
  have hRn : IsNormalDomE (awayE Y u0) := CentreLocus.isNormalDomE_awayE hYn hu0Y hu00
  let rt : E → E := fun u => Classical.choose (IsAlgClosed.exists_pow_nat_eq u he)
  have hrt : ∀ u, rt u ^ e = u := fun u => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq u he)
  have hUR : ∀ u ∈ U', u ∈ awayE Y u0 ∧ u⁻¹ ∈ awayE Y u0 := by
    intro u hu
    refine ⟨Algebra.subset_adjoin (Or.inl (hU'Y u hu)), ?_⟩
    refine inv_mem_awayE_of_dvd (c := ∏ x ∈ U'.erase u, x) (hU'Y u hu) (Subalgebra.prod_mem _ (fun x (hx : x ∈ U'.erase u) => hU'Y x (Finset.mem_of_mem_erase hx)))
      ?_ hu00
    rw [hu0]
    exact (Finset.prod_erase_mul U' (fun x => x) hu).symm
  obtain ⟨hEt, hB2n⟩ := isEtaleOver_adjoin_roots_of_units (awayE Y u0) hRn U' rt e he hUR (fun u _ => hrt u)
  have hRLo : awayE Y u0 ≤ Lo := ChartLocalization.awayE_le_of_inv_mem hYLo (hunit u0 hu0Lo hu0M)
  refine ⟨Algebra.adjoin k ((awayE Y u0 : Set E) ∪ rt '' (U' : Set E)), ?_, ?_, ?_, hB2n, ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset hRLo ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hic _ (isIntegral_of_pow_mem he (by rw [hrt]; exact hYLo (hU'Y u hu)))
  · exact fun x hx => Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
  · exact isEtaleOver_trans (isEtaleOver_awayE Y u0 hu0Y hu00) hEt
  · intro u hu
    refine ⟨rt u, Algebra.subset_adjoin (Or.inr ⟨(u : E), ?_, rfl⟩), hrt u⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)

set_option maxHeartbeats 4000000 in

theorem piecesJoinOverFibreProductRingLevel_of_twist [CharZero k] (hE : IsAlgClosed E) (K : IntermediateField k E) (σ : E ≃ₐ[K] E)
    (C C' : Subalgebra k E) (hC : IsNormalDomE C) (hC' : IsNormalDomE C')
    (B'' : Subalgebra k E) (Q'' : Ideal B'') (hQ'' : Q''.IsPrime) (hFB : fibreProductNormalization K C C' σ ≤ B'')
    (hB''n : IsNormalDomE B'') (hEtB : IsEtaleOverAt C B'' (idealSet Q'')) (hEtB' : IsEtaleOverAt (autImage K σ C') B'' (idealSet Q''))
    (jC jC' : Set E) (g g' ph t ph' t' : E) (e : ℕ) (he : 0 < e)
    (hgC : g ∈ C) (hg0 : g ≠ 0) (hgC' : g' ∈ C') (hg0' : g' ≠ 0) (hjC : jC ⊆ C) (hjC' : jC' ⊆ C')
    (hph : ph ∈ spanIn (awayE C g) jC) (hph0 : ph ≠ 0) (ht : t ^ e = ph)
    (hph' : ph' ∈ spanIn (awayE C' g') jC') (hph0' : ph' ≠ 0) (ht' : t' ^ e = ph')
    (hglue : spanIn (locE B'' Q'') jC = spanIn (locE B'' Q'') (σ '' jC'))
    (Nc Nc' : Subalgebra k E) (hNc : Nc = rootChart (awayE C g) (spanIn (awayE C g) jC) ph t)
    (hNc' : Nc' = rootChart (awayE C' g') (spanIn (awayE C' g') jC') ph' t')
    (P'' : Ideal (fibreProductNormalization K Nc Nc' σ)) (hP'' : P''.IsPrime)
    (τ : E ≃ₐ[K] E) (hτ : ∀ x ∈ IntermediateField.adjoin k (fibreProductNormalization K C C' σ : Set E), τ x = x)
    (Lo : Subalgebra k E) (mLo : Ideal Lo) (hmLo : mLo.IsPrime)
    (hNnLo : fibreProductNormalization K Nc Nc' σ ≤ Lo) (hPLo : idealSet mLo ∩ (fibreProductNormalization K Nc Nc' σ : Set E) = idealSet P'')
    (hunit : ∀ x ∈ Lo, x ∉ idealSet mLo → x⁻¹ ∈ Lo) (hic : ∀ x : E, IsIntegral Lo x → x ∈ Lo)
    (hBLo : ∀ x ∈ B'', τ x ∈ Lo ∧ (τ x ∈ idealSet mLo ↔ x ∈ idealSet Q'')) :
    letI := hQ'';
    ∃ (B0 : Subalgebra k E) (Q0 : Ideal B0) (hQ0 : Q0.IsPrime) (hF0 : fibreProductNormalization K C C' σ ≤ B0),
      letI := hQ0;
      ∃ ψ : Localization.AtPrime Q'' →+* Localization.AtPrime Q0,
      (∀ (x : E) (hx : x ∈ fibreProductNormalization K C C' σ),
        ψ (algebraMap B'' (Localization.AtPrime Q'') ⟨x, hFB hx⟩) = algebraMap B0 (Localization.AtPrime Q0) ⟨x, hF0 hx⟩) ∧
      ∃ (B1 : Subalgebra k E) (Q1 : Ideal B1) (hQ1 : Q1.IsPrime) (hB : B0 ≤ B1),
        Q0 = Q1.comap (Subalgebra.inclusion hB).toRingHom ∧ Nc ≤ B1 ∧ autImage K σ Nc' ≤ B1 ∧
        (∃ la ∈ B1, la ∉ idealSet Q1 ∧ σ t' = la * t) ∧
        ∀ U : Finset B1, (∀ u ∈ U, u ∉ Q1) →
          ∃ (B2 : Subalgebra k E) (Q2 : Ideal B2) (hQ2 : Q2.IsPrime) (hB2 : B1 ≤ B2),
            Q1 = Q2.comap (Subalgebra.inclusion hB2).toRingHom ∧ IsNormalDomE B2 ∧
            fibreProductNormalization K Nc Nc' σ ≤ B2 ∧ idealSet Q2 ∩ (fibreProductNormalization K Nc Nc' σ : Set E) = idealSet P'' ∧
            IsEtaleOverAt Nc B2 (idealSet Q2) ∧ IsEtaleOverAt (autImage K σ Nc') B2 (idealSet Q2) ∧
            ∀ u ∈ U, ∃ r ∈ B2, r ^ e = (u : E) := by
  classical
  haveI : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  haveI := hmLo
  have hfix : ∀ x ∈ fibreProductNormalization K C C' σ, τ x = x := fun x hx => hτ x (IntermediateField.subset_adjoin k _ hx)
  have hτC : ∀ x ∈ C, τ x = x := fun x hx => hfix x (le_fibreProductNormalization K C C' σ hx)
  have hτC' : ∀ x ∈ autImage K σ C', τ x = x := fun x hx => hfix x (autImage_le_fibreProductNormalization K C C' σ hx)
  have hNLo : Nc ≤ Lo := (le_fibreProductNormalization K Nc Nc' σ).trans hNnLo
  have hN'Lo : autImage K σ Nc' ≤ Lo := (autImage_le_fibreProductNormalization K Nc Nc' σ).trans hNnLo
  have hCA : C ≤ awayE C g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hC'A : C' ≤ awayE C' g' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAN : awayE C g ≤ Nc := by rw [hNc]; exact base_le_rootChart _ _ _ _
  have hAN' : awayE C' g' ≤ Nc' := by rw [hNc']; exact base_le_rootChart _ _ _ _
  have hginvA : g⁻¹ ∈ awayE C g := Algebra.subset_adjoin (Or.inr rfl)
  have hg'invA : g'⁻¹ ∈ awayE C' g' := Algebra.subset_adjoin (Or.inr rfl)
  have hgB : g ∈ B'' := hFB (le_fibreProductNormalization K C C' σ hgC)
  have hsg'C : σ g' ∈ autImage K σ C' := mem_autImage_of_mem K σ C' hgC'
  have hsg'B : σ g' ∈ B'' := hFB (autImage_le_fibreProductNormalization K C C' σ hsg'C)
  have hsg'0 : σ g' ≠ 0 := (map_ne_zero σ).mpr hg0'
  have hgQ : g ∉ idealSet Q'' := by
    intro h
    have h' := (hBLo g hgB).2.mpr h
    rw [hτC g hgC] at h'
    exact not_mem_idealSet_of_inv_mem hmLo hg0 (hNLo (hAN hginvA)) h'
  have hsg'Q : σ g' ∉ idealSet Q'' := by
    intro h
    have h' := (hBLo _ hsg'B).2.mpr h
    rw [hτC' _ hsg'C] at h'
    refine not_mem_idealSet_of_inv_mem hmLo hsg'0 ?_ h'
    rw [← map_inv₀]
    exact hN'Lo (mem_autImage_of_mem K σ Nc' (hAN' hg'invA))
  have hC'fg : (autImage K σ C').FG := (isNormalDomE_autImage K σ hC').1
  have hjC'σ : σ '' jC' ⊆ autImage K σ C' := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_autImage_of_mem K σ C' (hjC' hy)
  obtain ⟨H, c0, hHB, hc0B, hHQ, hHeq, hEtH, hEtH', hglH⟩ :=
    exists_common_awayE_of_etaleAt hQ'' hC.1 hC'fg ((le_fibreProductNormalization K C C' σ).trans hFB) ((autImage_le_fibreProductNormalization K C C' σ).trans hFB) hEtB hEtB'
      hjC hjC'σ hglue (B''.mul_mem hgB hsg'B) (mul_not_mem_idealSet'' hQ'' hgB hsg'B hgQ hsg'Q)
  have hB0Lo : autImage K τ B'' ≤ Lo := by
    intro x hx
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff] at hx
    have h1 := (hBLo _ hx).1
    rwa [AlgEquiv.apply_symm_apply] at h1
  have hF0 : fibreProductNormalization K C C' σ ≤ autImage K τ B'' := by
    intro x hx
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff]
    have h1 : τ.symm x = x := τ.symm_apply_eq.mpr (hfix x hx).symm
    rw [h1]
    exact hFB hx
  have hτH : τ H ∈ autImage K τ B'' := mem_autImage_of_mem K τ B'' hHB
  have hτHQ : τ H ∉ idealSet mLo := fun h => hHQ ((hBLo H hHB).2.mp h)
  have hτH0 : τ H ≠ 0 := ne_zero_of_not_mem_idealSet'' hτHQ
  have hsm : autImage K τ (awayE B'' H) = awayE (autImage K τ B'') (τ H) := autImage_awayE K τ B'' H
  have hCS : IsEtaleOver C (awayE (autImage K τ B'') (τ H)) := by
    have h1 := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage τ hEtH
    rwa [autImage_eq_self_of_forall_apply_eq K τ hτC, hsm] at h1
  have hC'S : IsEtaleOver (autImage K σ C') (awayE (autImage K τ B'') (τ H)) := by
    have h1 := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage τ hEtH'
    rwa [autImage_eq_self_of_forall_apply_eq K τ hτC', hsm] at h1
  have hglS : spanIn (awayE (autImage K τ B'') (τ H)) jC = spanIn (awayE (autImage K τ B'') (τ H)) (σ '' jC') := by
    have h1 := congrArg (fun X => τ '' X) hglH
    simp only [Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn, hsm] at h1
    rwa [image_eq_self_of_forall_fixed τ (fun x hx => hτC x (hjC hx)), image_eq_self_of_forall_fixed τ (fun x hx => hτC' x (hjC'σ hx))] at h1
  have hgS : g⁻¹ ∈ awayE (autImage K τ B'') (τ H) := by
    refine inv_mem_awayE_of_dvd (c := τ c0 * σ g') (hF0 (le_fibreProductNormalization K C C' σ hgC))
      ((autImage K τ B'').mul_mem (mem_autImage_of_mem K τ B'' hc0B) (hF0 (autImage_le_fibreProductNormalization K C C' σ hsg'C))) ?_ hτH0
    rw [hHeq, map_mul, map_mul, hτC g hgC, hτC' _ hsg'C]
    ring
  have hg'S : (σ g')⁻¹ ∈ awayE (autImage K τ B'') (τ H) := by
    refine inv_mem_awayE_of_dvd (c := τ c0 * g) (hF0 (autImage_le_fibreProductNormalization K C C' σ hsg'C))
      ((autImage K τ B'').mul_mem (mem_autImage_of_mem K τ B'' hc0B) (hF0 (le_fibreProductNormalization K C C' σ hgC))) ?_ hτH0
    rw [hHeq, map_mul, map_mul, hτC g hgC, hτC' _ hsg'C]
    ring
  have hSLo : awayE (autImage K τ B'') (τ H) ≤ Lo := ChartLocalization.awayE_le_of_inv_mem hB0Lo (hunit _ (hB0Lo hτH) hτHQ)
  have hSn : IsNormalDomE (awayE (autImage K τ B'') (τ H)) :=
    CentreLocus.isNormalDomE_awayE (isNormalDomE_autImage K τ hB''n) hτH hτH0
  have hB0S : autImage K τ B'' ≤ awayE (autImage K τ B'') (τ H) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hIJ : Q'' = (mLo.comap (Subalgebra.inclusion hB0Lo).toRingHom).comap (algEquivRestrictHomOfMapLE K τ B'' le_rfl) := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap, ← mem_idealSet_iff Q'' b, ← (hBLo b b.2).2]
    exact mem_idealSet_iff mLo ((Subalgebra.inclusion hB0Lo).toRingHom ((algEquivRestrictHomOfMapLE K τ B'' le_rfl) b))
  refine ⟨autImage K τ B'', mLo.comap (Subalgebra.inclusion hB0Lo).toRingHom, inferInstance, hF0, ?_⟩
  refine ⟨Localization.localRingHom Q'' _ (algEquivRestrictHomOfMapLE K τ B'' le_rfl) hIJ, ?_, ?_⟩
  · intro x hx
    rw [Localization.localRingHom_to_map]
    congr 1
    exact Subtype.ext (hfix x hx)
  set S := awayE (autImage K τ B'') (τ H) with hSdef
  have hCleS : C ≤ S := hCS.1
  have hC'leS : autImage K σ C' ≤ S := hC'S.1
  have hgAS : awayE C g ≤ S := ChartLocalization.awayE_le_of_inv_mem hCleS hgS
  have hg'AS : autImage K σ (awayE C' g') ≤ S := by
    rw [autImage_awayE]
    exact ChartLocalization.awayE_le_of_inv_mem hC'leS hg'S
  have hjCA : jC ⊆ awayE C g := fun x hx => hCA (hjC hx)
  have hJcA : spanIn (awayE C g) jC ⊆ awayE C g := spanIn_le_of_subset hjCA
  have hJc'A : spanIn (awayE C' g') jC' ⊆ awayE C' g' := spanIn_le_of_subset (fun x hx => hC'A (hjC' hx))
  have hphA : ph ∈ awayE C g := hJcA hph
  have hph'A : ph' ∈ awayE C' g' := hJc'A hph'
  have hJcS : spanIn S (spanIn (awayE C g) jC) = spanIn S jC := IdealDescent.spanIn_spanIn hgAS jC
  have hJ2eq : σ '' spanIn (awayE C' g') jC' = spanIn (autImage K σ (awayE C' g')) (σ '' jC') :=
    Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn σ _ _
  have hJ2S : spanIn S (σ '' spanIn (awayE C' g') jC') = spanIn S jC := by
    rw [hJ2eq, IdealDescent.spanIn_spanIn hg'AS, ← hglS]
  have hJ0S : spanIn S jC ⊆ S := spanIn_le_of_subset (fun x hx => hCleS (hjC hx))
  have hphJ0 : ph ∈ spanIn S jC := spanIn_mono_ring' hgAS jC hph
  have hsphJ0 : σ ph' ∈ spanIn S jC := by
    rw [← hJ2S]
    exact Submodule.subset_span (Set.mem_image_of_mem σ hph')
  have hsph0 : σ ph' ≠ 0 := (map_ne_zero σ).mpr hph0'
  have hst' : (σ t') ^ e = σ ph' := by rw [← map_pow, ht']
  have hphS : ph ∈ S := hJ0S hphJ0
  have hsphS : σ ph' ∈ S := hJ0S hsphJ0
  have hσA'sub : σ '' jC' ⊆ autImage K σ (awayE C' g') := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_autImage_of_mem K σ _ (hC'A (hjC' hy))
  obtain ⟨I1, hI1⟩ := exists_ideal_spanIn_eq_idealSet (B := S) (fun x hx => hgAS (hJcA hx))
  obtain ⟨I2, hI2⟩ := exists_ideal_spanIn_eq_idealSet (B := S) (S := σ '' spanIn (awayE C' g') jC') (by
    rw [hJ2eq]
    exact fun x hx => hg'AS (spanIn_le_of_subset hσA'sub hx))
  have hphJc : ph ∈ spanIn S (spanIn (awayE C g) jC) := by rw [hJcS]; exact hphJ0
  have hsphJ2 : σ ph' ∈ spanIn S (σ '' spanIn (awayE C' g') jC') := by rw [hJ2S]; exact hsphJ0
  have hY1n : IsNormalDomE (rootChart S (spanIn S (spanIn (awayE C g) jC)) ph t) :=
    isNormalDomE_rootChart hSn.1 I1 hI1 he ht hphJc
  have hY2n : IsNormalDomE (rootChart S (spanIn S (σ '' spanIn (awayE C' g') jC')) (σ ph') (σ t')) :=
    isNormalDomE_rootChart hSn.1 I2 hI2 he hst' hsphJ2
  have hY1Lo : rootChart S (spanIn S (spanIn (awayE C g) jC)) ph t ≤ Lo :=
    rootChart_le_of_integrallyClosed hSLo (div_mem_of_forall_mem_spanIn hSLo (fun y hy => hNLo (by
      rw [hNc]; exact div_mem_rootChart _ _ _ _ hJcA hphA hy))) hic
  have hY2Lo : rootChart S (spanIn S (σ '' spanIn (awayE C' g') jC')) (σ ph') (σ t') ≤ Lo :=
    rootChart_le_of_integrallyClosed hSLo (div_mem_of_forall_mem_spanIn hSLo (by
      rintro _ ⟨y, hy, rfl⟩
      rw [← map_div₀]
      exact hN'Lo (mem_autImage_of_mem K σ Nc' (by rw [hNc']; exact div_mem_rootChart _ _ _ _ hJc'A hph'A hy)))) hic
  have hsm1 : ∀ X : Subalgebra k E, autImage K (1 : E ≃ₐ[K] E) X = X := fun X =>
    autImage_eq_self_of_forall_apply_eq K 1 (fun _ _ => rfl)
  have hfibS : fibreProductNormalization K S S 1 = S := by
    unfold fibreProductNormalization
    rw [hsm1, Set.union_self, Algebra.adjoin_eq, normE_eq_self hSn]
  have hFE := rootChartFibreEtale_of_rootChartEtaleBaseChange rootChartEtaleBaseChange adjoinUnitRootEtaleNormal k E K S S 1 (spanIn S (spanIn (awayE C g) jC))
    (spanIn S (σ '' spanIn (awayE C' g') jC')) ph (σ ph') t (σ t') e hSn hSn ⟨I1, hI1⟩ ⟨I2, hI2⟩ hphJc hph0
    hsphJ2 hsph0 he ht hst' (isNormalDomE_fibreProductNormalization K 1 hSn.1 hSn.1) hY1n hY2n
    (by
      rw [hfibS, hsm1]
      intro P hP
      exact ⟨CentreLocus.isEtaleOverAt_of_isEtaleOver hP (FieldCriterion.isEtaleOver_refl S), CentreLocus.isEtaleOverAt_of_isEtaleOver hP (FieldCriterion.isEtaleOver_refl S)⟩)
    (by rw [hfibS, image_eq_self_of_forall_fixed (1 : E ≃ₐ[K] E) (fun _ _ => rfl), spanIn_spanIn, spanIn_spanIn, hJcS, hJ2S])
  set Y1 := rootChart S (spanIn S (spanIn (awayE C g) jC)) ph t with hY1
  set Y2 := rootChart S (spanIn S (σ '' spanIn (awayE C' g') jC')) (σ ph') (σ t') with hY2
  have hYn : IsNormalDomE (fibreProductNormalization K Y1 Y2 1) := isNormalDomE_fibreProductNormalization K 1 hY1n.1 hY2n.1
  have hY1Y : Y1 ≤ fibreProductNormalization K Y1 Y2 1 := le_fibreProductNormalization K Y1 Y2 1
  have hY2Y : Y2 ≤ fibreProductNormalization K Y1 Y2 1 := by
    have h := autImage_le_fibreProductNormalization K Y1 Y2 1
    rwa [hsm1] at h
  have hYLo : fibreProductNormalization K Y1 Y2 1 ≤ Lo := by
    intro x hx
    refine hic x (isIntegral_of_subalgebra_le ?_ ((mem_normE_iff _ x).mp hx).1)
    refine Algebra.adjoin_le (Set.union_subset hY1Lo ?_)
    rw [hsm1]
    exact hY2Lo
  set Y := fibreProductNormalization K Y1 Y2 1 with hYdef
  have hPY : (mLo.comap (Subalgebra.inclusion hYLo).toRingHom).IsPrime := inferInstance
  have hP1 : (mLo.comap (Subalgebra.inclusion hY1Lo).toRingHom).IsPrime := inferInstance
  have hP2 : (mLo.comap (Subalgebra.inclusion hY2Lo).toRingHom).IsPrime := inferInstance
  have hEtAS : IsEtaleOver (awayE C g) S := isEtaleOver_cancel (isEtaleOver_awayE C g hgC hg0) hCS hgAS
  have hEtA'S : IsEtaleOver (autImage K σ (awayE C' g')) S :=
    isEtaleOver_cancel (Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage σ (isEtaleOver_awayE C' g' hgC' hg0')) hC'S hg'AS
  have hR1 := EtaleBaseChange.rootChart_isEtaleOverAt_of_isEtaleOverAt k E (awayE C g) S (spanIn (awayE C g) jC) ph t e (CentreLocus.isNormalDomE_awayE hC hgC hg0)
    hSn (exists_ideal_spanIn_eq_idealSet hjCA) hph hph0 he ht _ hP1 (etaleAt_of_etaleSub (fun h => one_not_mem_pset hP1 h.1) hEtAS)
  rw [← hNc] at hR1
  have hR2 := EtaleBaseChange.rootChart_isEtaleOverAt_of_isEtaleOverAt k E (autImage K σ (awayE C' g')) S (σ '' spanIn (awayE C' g') jC') (σ ph') (σ t') e
    (isNormalDomE_autImage K σ (CentreLocus.isNormalDomE_awayE hC' hgC' hg0')) hSn
    (by rw [hJ2eq]; exact exists_ideal_spanIn_eq_idealSet hσA'sub)
    (Set.mem_image_of_mem σ hph') hsph0 he hst' _ hP2 (etaleAt_of_etaleSub (fun h => one_not_mem_pset hP2 h.1) hEtA'S)
  have hsmN' : autImage K σ Nc' = rootChart (autImage K σ (awayE C' g')) (σ '' spanIn (awayE C' g') jC') (σ ph') (σ t') := by
    rw [hNc']
    exact autImage_rootChart K σ _ _ ph' t' e he ht' hJc'A hph'A
  rw [← hsmN'] at hR2
  obtain ⟨hFE1, hFE2⟩ := hFE _ hPY
  rw [hsm1] at hFE2
  have hps1 : idealSet (mLo.comap (Subalgebra.inclusion hYLo).toRingHom) ∩ (Y1 : Set E) =
      idealSet (mLo.comap (Subalgebra.inclusion hY1Lo).toRingHom) := by
    rw [pset_comap_inclusion, pset_comap_inclusion]
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hY1Y h.1, h.2⟩, h.1⟩⟩
  have hps2 : idealSet (mLo.comap (Subalgebra.inclusion hYLo).toRingHom) ∩ (Y2 : Set E) =
      idealSet (mLo.comap (Subalgebra.inclusion hY2Lo).toRingHom) := by
    rw [pset_comap_inclusion, pset_comap_inclusion]
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hY2Y h.1, h.2⟩, h.1⟩⟩
  have hNcY := InitialCharts.isEtaleOverAt_trans_of_trace hPY hps1 hR1 hFE1
  have hN'Y := InitialCharts.isEtaleOverAt_trans_of_trace hPY hps2 hR2 hFE2
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hph0 (by rw [← ht, zero_pow he.ne'])
  have ht'0 : t' ≠ 0 := by
    rintro rfl
    exact hph0' (by rw [← ht', zero_pow he.ne'])
  have hst'0 : σ t' ≠ 0 := (map_ne_zero σ).mpr ht'0
  have htY1 : t ∈ Y1 := root_mem_rootChart _ _ ph t e he ht hphS
  have hst'Y2 : σ t' ∈ Y2 := root_mem_rootChart _ _ (σ ph') (σ t') e he hst' hsphS
  have hwY1 : σ ph' / ph ∈ Y1 :=
    div_mem_rootChart _ _ _ _ (by rw [hJcS]; exact hJ0S) hphS (by rw [hJcS]; exact hsphJ0)
  have hwiY2 : ph / σ ph' ∈ Y2 :=
    div_mem_rootChart _ _ _ _ (by rw [hJ2S]; exact hJ0S) hsphS (by rw [hJ2S]; exact hphJ0)
  have hlaY : σ t' / t ∈ Y := hYn.2 _ ⟨σ t', hY2Y hst'Y2, t, hY1Y htY1, ht0, rfl⟩
    (isIntegral_of_pow_mem he (by rw [div_pow, ← map_pow, ht', ht]; exact hY1Y hwY1))
  have hlaiY : (σ t' / t)⁻¹ ∈ Y := by
    rw [inv_div]
    exact hYn.2 _ ⟨t, hY1Y htY1, σ t', hY2Y hst'Y2, hst'0, rfl⟩
      (isIntegral_of_pow_mem he (by rw [div_pow, ← map_pow, ht', ht]; exact hY2Y hwiY2))
  refine ⟨Y, mLo.comap (Subalgebra.inclusion hYLo).toRingHom, hPY,
    hB0S.trans ((base_le_rootChart _ _ _ _).trans hY1Y), Ideal.ext fun x => Iff.rfl, hR1.1.trans hY1Y,
    hR2.1.trans hY2Y, ⟨σ t' / t, hlaY, not_mem_idealSet_of_inv_mem hPY (div_ne_zero hst'0 ht0) hlaiY,
      (div_mul_cancel₀ _ ht0).symm⟩, ?_⟩
  intro U hU
  obtain ⟨B2, hB2Lo, hYB2, hEtYB2, hB2n, hroots⟩ := exists_etaleSub_containing_roots_of_units hE hmLo hunit hic hYn hYLo he U hU
  have hQ2 : (mLo.comap (Subalgebra.inclusion hB2Lo).toRingHom).IsPrime := inferInstance
  have hps3 : idealSet (mLo.comap (Subalgebra.inclusion hB2Lo).toRingHom) ∩ (Y : Set E) =
      idealSet (mLo.comap (Subalgebra.inclusion hYLo).toRingHom) := by
    rw [pset_comap_inclusion, pset_comap_inclusion]
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hYB2 h.1, h.2⟩, h.1⟩⟩
  have hFB2 : fibreProductNormalization K Nc Nc' σ ≤ B2 :=
    normE_le_of_isNormalDomE (Algebra.adjoin_le (Set.union_subset (fun x hx => hYB2 (hY1Y (hR1.1 hx)))
      (fun x hx => hYB2 (hY2Y (hR2.1 hx))))) hB2n
  refine ⟨B2, _, hQ2, hYB2, Ideal.ext fun x => Iff.rfl, hB2n, hFB2, ?_,
    InitialCharts.isEtaleOverAt_trans_of_trace hQ2 hps3 hNcY (CentreLocus.isEtaleOverAt_of_isEtaleOver hQ2 hEtYB2),
    InitialCharts.isEtaleOverAt_trans_of_trace hQ2 hps3 hN'Y (CentreLocus.isEtaleOverAt_of_isEtaleOver hQ2 hEtYB2), hroots⟩
  rw [pset_comap_inclusion, ← hPLo]
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hFB2 h.2, h.1⟩, h.2⟩⟩

end Foliation.AllRanks.Global.Stages

end
