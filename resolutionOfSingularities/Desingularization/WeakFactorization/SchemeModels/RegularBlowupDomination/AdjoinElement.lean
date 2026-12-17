import Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.RegularQuotients
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.Statements
namespace Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def adjoinElement (S : Subalgebra k K) (w : K) : Subalgebra k K := Algebra.adjoin k ((S : Set K) ∪ {w})

theorem le_adjoinElement (S : Subalgebra k K) (w : K) : S ≤ adjoinElement S w := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem mem_adjoinElement_self (S : Subalgebra k K) (w : K) : w ∈ adjoinElement S w := by
  exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton w))

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

noncomputable def evalAdjoinElement (S : Subalgebra k K) (w : K) : S[X] →+* adjoinElement S w :=
  Polynomial.eval₂RingHom (Subalgebra.inclusion (le_adjoinElement S w)).toRingHom ⟨w, mem_adjoinElement_self S w⟩

theorem coe_evalAdjoinElement (S : Subalgebra k K) (w : K) (F : S[X]) :
    ((evalAdjoinElement S w F : adjoinElement S w) : K) = F.eval₂ (algebraMap S K) w := by
  simp only [evalAdjoinElement, Polynomial.coe_eval₂RingHom]
  exact (Polynomial.hom_eval₂ F _ ((adjoinElement S w).val : adjoinElement S w →+* K) _).trans rfl

theorem evalAdjoinElement_C (S : Subalgebra k K) (w : K) (r : S) :
    evalAdjoinElement S w (C r) = Subalgebra.inclusion (le_adjoinElement S w) r := by
  simp [evalAdjoinElement]

theorem evalAdjoinElement_surjective (S : Subalgebra k K) (w : K) : Function.Surjective (evalAdjoinElement S w) := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ Algebra.adjoin k ((S : Set K) ∪ {w}) := hx
  have key : ∃ F : S[X], F.eval₂ (algebraMap S K) w = x := by
    clear hx
    induction hx' using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨C ⟨y, hy⟩, by simp⟩
      · rw [Set.mem_singleton_iff] at hy
        exact ⟨X, by simp [hy]⟩
    | algebraMap r =>
      exact ⟨C (algebraMap k S r), by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨F, hF⟩ := hy
      obtain ⟨G, hG⟩ := hz
      exact ⟨F + G, by rw [Polynomial.eval₂_add, hF, hG]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨F, hF⟩ := hy
      obtain ⟨G, hG⟩ := hz
      exact ⟨F * G, by rw [Polynomial.eval₂_mul, hF, hG]⟩
  obtain ⟨F, hF⟩ := key
  exact ⟨F, Subtype.ext (by rw [coe_evalAdjoinElement, hF])⟩

theorem isNoetherianRing_adjoinElement (S : Subalgebra k K) [IsNoetherianRing S] (w : K) : IsNoetherianRing (adjoinElement S w) := by
  exact isNoetherianRing_of_surjective S[X] _ (evalAdjoinElement S w) (evalAdjoinElement_surjective S w)

private theorem exists_mul_eq_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ a s : A, s ∉ p ∧ x * s = a := by
  have hx' : x ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹}) := hx
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  clear hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨⟨y, hy⟩, 1, h1, by simp⟩
    · refine ⟨1, b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        rw [show b = 0 from Subtype.ext h0]
        exact p.zero_mem
      simp [hb0]
  | algebraMap r =>
    exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, s, hs, hy⟩ := hy
    obtain ⟨c, t, ht, hz⟩ := hz
    refine ⟨a * t + c * s, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (t : K) * hy + (s : K) * hz
  | mul y z _ _ hy hz =>
    obtain ⟨a, s, hs, hy⟩ := hy
    obtain ⟨c, t, ht, hz⟩ := hz
    refine ⟨a * c, s * t, fun h => (hp.mem_or_mem h).elim hs ht, ?_⟩
    push_cast
    linear_combination (z * t) * hy + (a : K) * hz

theorem inclusion_mem_maximalIdeal_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) [IsLocalRing (_root_.Desingularization.LogRegularModels.localizationAt A p)] (y : A) :
    (Subalgebra.inclusion (le_localizationAt A p) y) ∈ maximalIdeal (_root_.Desingularization.LogRegularModels.localizationAt A p) ↔ y ∈ p := by
  have hy0 : ∀ {z : A}, z ∉ p → (z : K) ≠ 0 := fun {z} hz h0 =>
    hz (by rw [show z = 0 from Subtype.ext h0]; exact p.zero_mem)
  constructor
  · intro hm
    by_contra hy
    have hinv : (y : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨y, hy, rfl⟩)
    apply (IsLocalRing.mem_maximalIdeal _).1 hm
    refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext ?_)
    show (y : K) * (y : K)⁻¹ = 1
    exact mul_inv_cancel₀ (hy0 hy)
  · intro hyp
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have h1 : ((u⁻¹ : _ˣ) : _root_.Desingularization.LogRegularModels.localizationAt A p) *
        Subalgebra.inclusion (le_localizationAt A p) y = 1 := by
      rw [← hu]; exact u.inv_mul
    have h1' : (((u⁻¹ : _ˣ) : _root_.Desingularization.LogRegularModels.localizationAt A p) : K) * (y : K) = 1 :=
      congrArg Subtype.val h1
    obtain ⟨a, s, hs, hv⟩ := exists_mul_eq_of_mem_localizationAt hp
      (((u⁻¹ : _ˣ) : _root_.Desingularization.LogRegularModels.localizationAt A p)).2
    apply hs
    have hsa : s = y * a := Subtype.ext (by
      push_cast
      linear_combination (-(s : K)) * h1' + (y : K) * hv)
    rw [hsa]
    exact p.mul_mem_right a hyp

theorem isRegularLocalRing_chart_quotient (S : Subalgebra k K) [IsLocalRing S] [IsNoetherianRing S] (a b : S) (ha : (a : K) ≠ 0)
    (hpa : (Ideal.span {a}).IsPrime) (w : K) (hw : w = (b : K) / a) (p : Ideal (adjoinElement S w)) (hp : p.IsPrime)
    (hpm : ∀ r : S, Subalgebra.inclusion (le_adjoinElement S w) r ∈ p ↔ r ∈ maximalIdeal S)
    (J : Ideal S) (haJ : a ∈ J) (hbJ : b ∈ J) (hJ : IsRegularLocalRing (S ⧸ J)) :
    IsRegularLocalRing (_root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p ⧸
      J.map (Subalgebra.inclusion ((le_adjoinElement S w).trans (le_localizationAt _ p))).toRingHom) := by
  classical
  haveI := hJ
  haveI := hp
  
  have hJm : ∀ j ∈ J, j ∈ maximalIdeal S := fun j hj => by
    rw [maximalIdeal_eq_comap_quotient J, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hj]
    exact zero_mem _
  by_cases hb : b ∈ Ideal.span {a}
  · 
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hb
    have hwc : w = (c : K) := by
      rw [hw, ← hc]
      push_cast
      field_simp
    have hTS : adjoinElement S w ≤ S := by
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hwc]
        exact c.2
    have hRS : _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p ≤ S := by
      apply Algebra.adjoin_le
      rintro x (hx | ⟨t, ht, rfl⟩)
      · exact hTS hx
      · have htS : (t : K) ∈ S := hTS t.2
        have hts : Subalgebra.inclusion (le_adjoinElement S w) ⟨t, htS⟩ = t := Subtype.ext rfl
        have hm : (⟨t, htS⟩ : S) ∉ maximalIdeal S := by
          rw [← hpm, hts]
          exact ht
        have hu : IsUnit (⟨t, htS⟩ : S) := by
          by_contra h
          exact hm ((IsLocalRing.mem_maximalIdeal _).2 h)
        obtain ⟨u, hu⟩ := hu
        have h1 : (((u⁻¹ : Sˣ) : S) : K) * (t : K) = 1 := by
          have := congrArg Subtype.val (u.inv_mul)
          rw [hu] at this
          exact this
        show (t : K)⁻¹ ∈ S
        rw [← eq_inv_of_mul_eq_one_left h1]
        exact ((u⁻¹ : Sˣ) : S).2
    have hSR : S ≤ _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p :=
      (le_adjoinElement S w).trans (le_localizationAt _ p)
    have heq := le_antisymm hRS hSR
    let e := (Subalgebra.equivOfEq S _ heq.symm).toRingEquiv
    have he : (Subalgebra.inclusion hSR).toRingHom = (e : S →+* _) := RingHom.ext fun x => rfl
    exact IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv J _ e (by rw [← he]))
  · 
    have hφsurj := evalAdjoinElement_surjective S w
    have hker : ∀ F : S[X], evalAdjoinElement S w F = 0 → F ∈ J.map (C : S →+* S[X]) := by
      intro F hF
      have h0 : F.eval₂ (algebraMap S K) w = 0 := by
        rw [← coe_evalAdjoinElement, hF]
        rfl
      have hmem := mem_span_C_mul_X_sub_C_of_eval_ratio (algebraMap S K) (fun x y h => Subtype.ext h) ha hpa hb
        F.natDegree F rfl (by rw [show algebraMap S K b / algebraMap S K a = w from hw.symm]; exact h0)
      refine Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_) hmem
      exact sub_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ haJ)) (Ideal.mem_map_of_mem _ hbJ)
    have hunit : ∀ t : adjoinElement S w, t ∉ p →
        IsUnit (Subalgebra.inclusion (le_localizationAt (adjoinElement S w) p) t) := by
      intro t ht
      have ht0 : (t : K) ≠ 0 := fun h0 => ht (by rw [show t = 0 from Subtype.ext h0]; exact p.zero_mem)
      have hinv : (t : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p :=
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨t, ht, rfl⟩)
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ht0))
    have h1p : (1 : adjoinElement S w) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
    let ι : adjoinElement S w →+* _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p :=
      (Subalgebra.inclusion (le_localizationAt (adjoinElement S w) p)).toRingHom
    let σ : S →+* _root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p :=
      (Subalgebra.inclusion ((le_adjoinElement S w).trans (le_localizationAt _ p))).toRingHom
    let ιT : S →+* adjoinElement S w := (Subalgebra.inclusion (le_adjoinElement S w)).toRingHom
    let I : Ideal (_root_.Desingularization.LogRegularModels.localizationAt (adjoinElement S w) p) := J.map σ
    let π : S[X] →+* (S ⧸ J)[X] := Polynomial.mapRingHom (Ideal.Quotient.mk J)
    have hπsurj : Function.Surjective π := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
    have hkerπ : RingHom.ker π = J.map (C : S →+* S[X]) := by
      simp only [π, Polynomial.ker_mapRingHom, Ideal.mk_ker]
    let P' : Ideal S[X] := p.comap (evalAdjoinElement S w)
    have hkerP' : RingHom.ker π ≤ P' := by
      rw [hkerπ, Ideal.map_le_iff_le_comap]
      intro j hj
      show evalAdjoinElement S w (C j) ∈ p
      rw [evalAdjoinElement_C, hpm]
      exact hJm j hj
    let P : Ideal (S ⧸ J)[X] := P'.map π
    haveI hPprime : P.IsPrime := Ideal.map_isPrime_of_surjective hπsurj hkerP'
    have hcomapP : P.comap π = P' := by
      rw [Ideal.comap_map_of_surjective _ hπsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkerP']
    have hmemP : ∀ F : S[X], π F ∈ P ↔ evalAdjoinElement S w F ∈ p := by
      intro F
      rw [← Ideal.mem_comap, hcomapP]
      rfl
    have hCP : P.comap (C : S ⧸ J →+* (S ⧸ J)[X]) = maximalIdeal (S ⧸ J) := by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h1 : (C (Ideal.Quotient.mk J s) : (S ⧸ J)[X]) = π (C s) := (Polynomial.map_C _).symm
      rw [Ideal.mem_comap, h1, hmemP, evalAdjoinElement_C, hpm, maximalIdeal_eq_comap_quotient J, Ideal.mem_comap]
    let θ0 : S ⧸ J →+* _ ⧸ I := Ideal.quotientMap I σ Ideal.le_comap_map
    let θ : (S ⧸ J)[X] →+* _ ⧸ I := Polynomial.eval₂RingHom θ0 (Ideal.Quotient.mk I (ι ⟨w, mem_adjoinElement_self S w⟩))
    have hθ : θ.comp π = (Ideal.Quotient.mk I).comp (ι.comp (evalAdjoinElement S w)) := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [θ, θ0, π, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Ideal.quotientMap_mk, evalAdjoinElement_C]
        rfl
      · simp only [θ, π, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, evalAdjoinElement]
    have hθ' : ∀ F : S[X], θ (π F) = Ideal.Quotient.mk I (ι (evalAdjoinElement S w F)) := fun F =>
      RingHom.congr_fun hθ F
    
    have hden : ∀ x ∈ I, ∃ s : adjoinElement S w, s ∉ p ∧ ∃ y ∈ J.map ιT, ι s * x = ι y := by
      intro x hx
      have hx' : x ∈ Submodule.span _ (σ '' (J : Set S)) := hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        exact ⟨1, h1p, ιT j, Ideal.mem_map_of_mem _ hj, by rw [map_one, one_mul]; rfl⟩
      | zero => exact ⟨1, h1p, 0, zero_mem _, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨s, hs, u, hu, hsu⟩ := hx
        obtain ⟨t, ht, v, hv, htv⟩ := hy
        refine ⟨s * t, fun h => (hp.mem_or_mem h).elim hs ht, t * u + s * v,
          add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ hv), ?_⟩
        rw [map_mul, map_add, map_mul, map_mul, ← hsu, ← htv]
        ring
      | smul r x _ hx =>
        obtain ⟨s, hs, u, hu, hsu⟩ := hx
        obtain ⟨a', s', hs', hr⟩ := exists_mul_eq_of_mem_localizationAt hp r.2
        have hr' : r * ι s' = ι a' := Subtype.ext hr
        refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', a' * u, Ideal.mul_mem_left _ _ hu, ?_⟩
        rw [smul_eq_mul, map_mul, map_mul, ← hsu, ← hr']
        ring
    letI : Algebra (S ⧸ J)[X] (_ ⧸ I) := θ.toAlgebra
    haveI hloc : IsLocalization.AtPrime (_ ⧸ I) P := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨f, hf⟩
        obtain ⟨F, rfl⟩ := hπsurj f
        have hF : evalAdjoinElement S w F ∉ p := fun h => hf ((hmemP F).2 h)
        show IsUnit (θ (π F))
        rw [hθ']
        exact (hunit _ hF).map _
      · intro z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨t, s, hs, hrs⟩ := exists_mul_eq_of_mem_localizationAt hp r.2
        obtain ⟨G, hG⟩ := hφsurj t
        obtain ⟨H, hH⟩ := hφsurj s
        refine ⟨(π G, ⟨π H, fun h => hs (by rw [← hH]; exact (hmemP H).1 h)⟩), ?_⟩
        show Ideal.Quotient.mk I r * θ (π H) = θ (π G)
        rw [hθ', hθ', hG, hH, ← map_mul]
        congr 1
        exact Subtype.ext hrs
      · intro x y hxy
        obtain ⟨F, rfl⟩ := hπsurj x
        obtain ⟨G, rfl⟩ := hπsurj y
        have hxy' : θ (π F) = θ (π G) := hxy
        rw [hθ', hθ', Ideal.Quotient.eq, ← map_sub, ← map_sub] at hxy'
        obtain ⟨s, hs, y, hy, hsy⟩ := hden _ hxy'
        have hmapT : J.map ιT = (J.map (C : S →+* S[X])).map (evalAdjoinElement S w) := by
          rw [Ideal.map_map]
          congr 1
          exact (RingHom.ext (evalAdjoinElement_C S w)).symm
        rw [hmapT, Ideal.mem_map_iff_of_surjective _ hφsurj] at hy
        obtain ⟨g, hg, rfl⟩ := hy
        obtain ⟨H, rfl⟩ := hφsurj s
        have hsy' : evalAdjoinElement S w H * evalAdjoinElement S w (F - G) = evalAdjoinElement S w g := by
          apply Subalgebra.inclusion_injective (le_localizationAt (adjoinElement S w) p)
          rw [map_mul]
          exact hsy
        have hHFG : H * (F - G) ∈ J.map (C : S →+* S[X]) := by
          have := hker (H * (F - G) - g) (by rw [map_sub, map_mul, hsy', sub_self])
          simpa using add_mem this hg
        refine ⟨⟨π H, fun h => hs ((hmemP H).1 h)⟩, ?_⟩
        show π H * π F = π H * π G
        rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, ← RingHom.mem_ker, hkerπ]
        exact hHFG
    haveI := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal (S ⧸ J) P hCP
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (_ ⧸ I)).toRingEquiv

end Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination
