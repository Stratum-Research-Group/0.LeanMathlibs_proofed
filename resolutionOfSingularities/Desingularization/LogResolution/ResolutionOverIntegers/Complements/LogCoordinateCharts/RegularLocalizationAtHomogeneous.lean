import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LocalizationAtNoetherianLocal
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
open scoped BigOperators
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toLocalization_mem_maximalIdeal_of_mem {B : Subalgebra k K} (q : Ideal B) [q.IsPrime] {b : B} (hb : b ∈ q) :
    toLocalization B q b ∈ @maximalIdeal (localizationAt B q) _ (isLocalRing_localizationAt q) := by
  letI := (toLocalization B q).toAlgebra
  have := isLocalization_localizationAt B q
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B q) q b).2 hb

theorem mem_of_toLocalization_mem_maximalIdeal {B : Subalgebra k K} (q : Ideal B) [q.IsPrime] {b : B}
    (hb : toLocalization B q b ∈ @maximalIdeal (localizationAt B q) _ (isLocalRing_localizationAt q)) : b ∈ q := by
  letI := (toLocalization B q).toAlgebra
  have := isLocalization_localizationAt B q
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B q) q b).1 hb

theorem isRegularLocalRing_localizationAt_of_homogeneous_le {n : ℕ} (G : TorusGrading k K n) {B : Subalgebra k K} (hB : G.IsHomogeneous B) [IsNoetherianRing B]
    {q q0 : Ideal B} [hq : q.IsPrime] [hq0 : q0.IsPrime] (hle : q0 ≤ q)
    (hhom : ∀ x : B, IsHomogeneous G (x : K) → x ∈ q → x ∈ q0)
    (hsum : ∀ (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → B), (∀ l ∈ s, (c l : K) ∈ G.pc l) →
      ∑ l ∈ s, c l ∈ q0 → ∀ l ∈ s, c l ∈ q0)
    (hfib : IsRegularLocalRing (localizationAt B q ⧸ q0.map (toLocalization B q)))
    [IsRegularLocalRing (localizationAt B q0)] {s : ℕ} (t : Fin s → B) (ht : ∀ i, IsHomogeneous G (t i : K))
    (hx : IsPartOfRegularSystemOfParameters (fun i => toLocalization B q0 (t i))) :
    ∃ _ : IsRegularLocalRing (localizationAt B q), IsPartOfRegularSystemOfParameters (fun i => toLocalization B q (t i)) := by
  classical
  haveI : IsLocalRing (localizationAt B q) := isLocalRing_localizationAt q
  haveI : IsNoetherianRing (localizationAt B q) := isNoetherianRing_localizationAt q
  let T0 : Set (localizationAt B q0) := {r | ∃ h : B, IsHomogeneous G (h : K) ∧ h ∈ q0 ∧ toLocalization B q0 h = r}
  have hT0m : T0 ⊆ maximalIdeal (localizationAt B q0) := by
    rintro _ ⟨h, -, hh, rfl⟩
    exact toLocalization_mem_maximalIdeal_of_mem q0 hh
  have hT0 : Ideal.span T0 = maximalIdeal (localizationAt B q0) := by
    apply le_antisymm ((Ideal.span_le).2 hT0m)
    letI := (toLocalization B q0).toAlgebra
    have := isLocalization_localizationAt B q0
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q0 (localizationAt B q0), Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨c, hcB, hcG, hcq, hbc⟩ := exists_homogeneous_decomposition_mem_of_mem G hB hsum b hb
    have e : b = ∑ l ∈ c.support, (⟨c l, hcB l⟩ : B) := Subtype.ext (by rw [hbc]; simp [Finsupp.sum])
    show algebraMap B (localizationAt B q0) b ∈ Ideal.span T0
    rw [e, map_sum]
    exact Ideal.sum_mem _ fun l _ => Ideal.subset_span ⟨_, ⟨l, hcG l⟩, hcq l, rfl⟩
  obtain ⟨c, y, hyT, hspan0, hdim0⟩ := exists_append_span_eq_maximalIdeal _ hx T0 hT0m hT0
  choose hy hyG hyq hyeq using hyT
  let W : Fin (s + c) → B := Fin.append t hy
  have hWG : ∀ i, IsHomogeneous G (W i : K) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [W, Fin.append_left]; exact ht i
    · simp only [W, Fin.append_right]; exact hyG j
  choose δ hδ using hWG
  have hAW : Fin.append (fun i => toLocalization B q0 (t i)) y = fun i => toLocalization B q0 (W i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [W]
    · simp [W, hyeq]
  have hq0W : ∀ b ∈ q0, (b : K) ∈ spanIn (localizationAt B q) (Set.range fun i => (W i : K)) := by
    intro b hb
    obtain ⟨cc, hcB, hcG, hcq, hbc⟩ := exists_homogeneous_decomposition_mem_of_mem G hB hsum b hb
    rw [hbc, Finsupp.sum]
    show _ ∈ Submodule.span (localizationAt B q) (Set.range fun i => (W i : K))
    refine Submodule.sum_mem _ fun l _ => ?_
    apply mem_spanIn_localizationAt_of_mem_piece G hB hq0 hhom (fun i => (W i : K)) δ hδ (hcG l)
    have hm := toLocalization_mem_maximalIdeal_of_mem q0 (hcq l)
    rw [← hspan0, hAW] at hm
    exact (mem_span_range_iff_mem_spanIn (fun i => toLocalization B q0 (W i)) _).1 hm
  let WR : Fin (s + c) → localizationAt B q := fun i => toLocalization B q (W i)
  have hQW : q0.map (toLocalization B q) ≤ Ideal.span (Set.range WR) := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    show toLocalization B q b ∈ Ideal.span (Set.range WR)
    rw [mem_span_range_iff_mem_spanIn]
    exact hq0W b hb
  have hQm : q0.map (toLocalization B q) ≤ maximalIdeal (localizationAt B q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact toLocalization_mem_maximalIdeal_of_mem q (hle hb)
  set Q := q0.map (toLocalization B q) with hQdef
  let Mb := maximalIdeal (localizationAt B q ⧸ Q)
  have hMfg : Submodule.FG Mb := (IsNoetherian.noetherian Mb)
  have hgf := Submodule.FG.finite_generators hMfg
  let N := hgf.toFinset.card
  let e : Fin N ≃ hgf.toFinset := hgf.toFinset.equivFin.symm
  let z : Fin N → localizationAt B q := fun j => Function.surjInv Ideal.Quotient.mk_surjective ((e j : _) : localizationAt B q ⧸ Q)
  have hz : ∀ j, Ideal.Quotient.mk Q (z j) = (e j : localizationAt B q ⧸ Q) := fun j =>
    Function.surjInv_eq Ideal.Quotient.mk_surjective _
  have hgenM : ∀ g ∈ Mb.generators, g ∈ Mb := fun g hg => by
    rw [← Mb.span_generators]; exact Ideal.subset_span hg
  have hzm : ∀ j, z j ∈ maximalIdeal (localizationAt B q) := fun j => by
    rw [← mk_mem_maximalIdeal_quotient_iff Q hQm, hz j]
    have := (e j).2
    rw [Set.Finite.mem_toFinset] at this
    exact hgenM _ this
  have hrange : Set.range (fun j => Ideal.Quotient.mk Q (z j)) = Mb.generators := by
    ext g
    constructor
    · rintro ⟨j, rfl⟩
      show Ideal.Quotient.mk Q (z j) ∈ _
      rw [hz j]
      have := (e j).2
      rwa [Set.Finite.mem_toFinset] at this
    · intro hg
      have hg' : g ∈ hgf.toFinset := by rw [Set.Finite.mem_toFinset]; exact hg
      refine ⟨e.symm ⟨g, hg'⟩, ?_⟩
      show Ideal.Quotient.mk Q (z _) = g
      rw [hz]; simp
  have hN : (N : WithBot ℕ∞) = ringKrullDim (localizationAt B q ⧸ Q) := by
    rw [← hfib.spanFinrank_maximalIdeal, ← Submodule.FG.generators_ncard hMfg, Set.ncard_eq_toFinset_card _ hgf]
  let F : Fin (s + c + N) → localizationAt B q := Fin.append WR z
  have hWq0 : ∀ i, W i ∈ q0 := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [W, Fin.append_left]; exact mem_of_toLocalization_mem_maximalIdeal q0 (hx.1 i)
    · simp only [W, Fin.append_right]; exact hyq j
  have hFm : ∀ i, F i ∈ maximalIdeal (localizationAt B q) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [F, Fin.append_left, WR]
      exact toLocalization_mem_maximalIdeal_of_mem q (hle (hWq0 i))
    · simp only [F, Fin.append_right]; exact hzm j
  have hFspan : Ideal.span (Set.range F) = maximalIdeal (localizationAt B q) := by
    apply le_antisymm (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hFm i))
    intro r hr
    have h1 : Ideal.Quotient.mk Q r ∈ Mb := (mk_mem_maximalIdeal_quotient_iff Q hQm r).2 hr
    have h1' : Ideal.Quotient.mk Q r ∈ Submodule.span (localizationAt B q ⧸ Q) Mb.generators := by
      rw [Submodule.span_generators]; exact h1
    rw [← hrange] at h1'
    have h2 : Ideal.Quotient.mk Q r ∈ (Ideal.span (Set.range z)).map (Ideal.Quotient.mk Q) := by
      rw [Ideal.map_span, ← Set.range_comp]; exact h1'
    obtain ⟨r', hr', hrr'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h2
    have h3 : r - r' ∈ Q := by rw [← Ideal.Quotient.eq]; exact hrr'.symm
    have hz' : Ideal.span (Set.range z) ≤ Ideal.span (Set.range F) :=
      Ideal.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Fin.natAdd _ j, by simp [F]⟩)
    have hW' : Ideal.span (Set.range WR) ≤ Ideal.span (Set.range F) :=
      Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd _ i, by simp [F]⟩)
    have e : r = r' + (r - r') := by ring
    rw [e]
    exact Ideal.add_mem _ (hz' hr') (hW' (hQW h3))
  have hsf : ((maximalIdeal (localizationAt B q)).spanFinrank : WithBot ℕ∞) ≤ ((s + c + N : ℕ) : WithBot ℕ∞) := by
    rw [← hFspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := localizationAt B q) (Set.finite_range F)
    have h2 : (Set.range F).ncard ≤ s + c + N := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    exact_mod_cast h1.trans h2
  have hge : ((s + c + N : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (localizationAt B q) := by
    have := ringKrullDim_add_ringKrullDim_quotient_le (B := B) (q := q) (q0 := q0) hle
    rw [hdim0, ← hN] at this
    push_cast at this ⊢
    exact this
  have hdim : ringKrullDim (localizationAt B q) = ((s + c + N : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal _).trans hsf) hge
  haveI hreg : IsRegularLocalRing (localizationAt B q) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hsf.trans hge)
  have hli := Desingularization.LogResolution.ExistenceOfResolution.StrictNormalCrossings.RegularSystemOfParameters.linearIndependent_toCotangent_of_span_eq_maximalIdeal F hFspan hdim hFm
  let ι : Fin s → Fin (s + c + N) := fun i => Fin.castAdd N (Fin.castAdd c i)
  have hFι : ∀ i, F (ι i) = toLocalization B q (t i) := fun i => by simp [F, ι, WR, W]
  have hxm : ∀ i, toLocalization B q (t i) ∈ maximalIdeal (localizationAt B q) := fun i => hFι i ▸ hFm (ι i)
  refine ⟨hreg, hxm, ?_⟩
  have h2 := hli.comp ι (fun a b h => by simpa [ι] using h)
  convert h2 using 1
  funext i
  simp only [Function.comp]
  congr 1
  exact Subtype.ext (hFι i).symm

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity
