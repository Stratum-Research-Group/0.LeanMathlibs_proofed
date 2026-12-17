import Foliation.Curves.LocalToGlobal.IndEtaleRegularFact
import Foliation.Curves.LocalToGlobal.NoetherianOfAdicallyClosed
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

lemma mem_of_forall_mem_sup_pow {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (J : Ideal S) (r : S) (h : ∀ n : ℕ, r ∈ J ⊔ maximalIdeal S ^ n) : r ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ J) (maximalIdeal S)
    (maximalIdeal.isMaximal S).ne_top
  have hmem : Ideal.Quotient.mk J r ∈ (⨅ i : ℕ, maximalIdeal S ^ i • ⊤ : Submodule S (S ⧸ J)) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.1 (h n)
    have hj0 : Ideal.Quotient.mk J j = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hj
    have : Ideal.Quotient.mk J (j + z) = z • Ideal.Quotient.mk J 1 := by
      rw [map_add, hj0, zero_add, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        mul_one]
    rw [this]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  rw [hK, Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmem

theorem mem_of_forall_mem_sup_pow_of_localIndEtale {P R : Type u} [CommRing P] [CommRing R] [IsLocalRing P]
    [IsNoetherianRing P] [IsLocalRing R] [Algebra P R] (hR : Algebra.LocalIndEtale P R)
    (hmfg : (maximalIdeal R).FG) :
    ∀ J : Ideal R, J.FG → ∀ r : R, (∀ n : ℕ, r ∈ J ⊔ maximalIdeal R ^ n) → r ∈ J := by
  classical
  intro J hJ r hr
  obtain ⟨t, ht⟩ := hJ
  obtain ⟨s, hs⟩ := hmfg
  have hR' := hR
  obtain ⟨_, ι, Rα, hdir, hcov, hα⟩ := hR'
  obtain ⟨i, hi⟩ := Algebra.exists_forall_mem_of_directed_subalgebras Rα hdir hcov (insert r (t ∪ s))
  obtain ⟨hloc, hess⟩ := hα i
  have : IsLocalRing (Rα i) := Local.Uniformization.isLocalRing_of_essentiallyEtale hess
  have : IsNoetherianRing (Rα i) := Algebra.isNoetherianRing_of_essentiallyEtale hess
  have : IsLocalHom (algebraMap (Rα i) R) := ⟨fun a ha => hloc.map_nonunit a ha⟩
  have : Module.FaithfullyFlat (Rα i) R :=
    Algebra.faithfullyFlatLocalIndEtaleOverEssentiallyEtale P (Rα i) R hess hR inferInstance
  let f : Rα i →+* R := algebraMap (Rα i) R
  have hf : ∀ y : Rα i, f y = y := fun _ => rfl
  let J0 : Ideal (Rα i) := Ideal.span {y | f y ∈ t}
  have hJ0 : J0.map f = J := by
    rw [Ideal.map_span, ← ht]
    congr 1
    ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · intro hy
      exact ⟨⟨y, hi y (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_coe.1 hy)))⟩, hy, rfl⟩
  have hm : (maximalIdeal (Rα i)).map f = maximalIdeal R := by
    apply le_antisymm
    · refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
      exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hy (isUnit_of_map_unit f y hu)
    · rw [← hs, Ideal.span_le]
      intro y hy
      have hyR : y ∈ maximalIdeal R := hs ▸ Ideal.subset_span hy
      let y' : Rα i := ⟨y, hi y (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_coe.1 hy)))⟩
      have hy' : y' ∈ maximalIdeal (Rα i) :=
        (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hyR (hu.map f)
      exact Ideal.mem_map_of_mem f hy'
  let r' : Rα i := ⟨r, hi r (Finset.mem_insert_self _ _)⟩
  have hr' : r' ∈ J0 := by
    apply mem_of_forall_mem_sup_pow
    intro n
    have h1 : f r' ∈ (J0 ⊔ maximalIdeal (Rα i) ^ n).map f := by
      rw [Ideal.map_sup, Ideal.map_pow, hJ0, hm]
      exact hr n
    rwa [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat] at h1
  have h2 := Ideal.mem_map_of_mem f hr'
  rwa [hJ0] at h2

theorem isNoetherianRing_of_localIndEtale {P R : Type u} [CommRing P] [CommRing R] [IsLocalRing P]
    [IsNoetherianRing P] [IsLocalRing R] [Algebra P R] (hR : Algebra.LocalIndEtale P R) :
    IsNoetherianRing R := by
  have hm := Local.Uniformization.map_maximalIdeal_of_localIndEtale hR
  have hfg : (maximalIdeal R).FG := hm ▸ Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal P)) _
  exact isNoetherianRing_of_fg_ideals_adicClosed hfg (mem_of_forall_mem_sup_pow_of_localIndEtale hR hfg)

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

theorem regularOfLocalIndEtaleOverRegular : RegularOfLocalIndEtaleOverRegular.{u} := by
  intro P R _ _ _ _ _ hR
  have : IsNoetherianRing R := isNoetherianRing_of_localIndEtale hR
  have : IsLocalHom (algebraMap P R) := hR.1
  have : Module.Flat P R := Algebra.flat_of_localIndEtale hR
  have : Algebra.HasGoingDown P R := Algebra.HasGoingDown.of_flat
  have hm := Local.Uniformization.map_maximalIdeal_of_localIndEtale hR
  have : (maximalIdeal R).LiesOver (maximalIdeal P) := by
    constructor
    ext a
    simp only [Ideal.under_def, Ideal.mem_comap]
    constructor
    · intro ha
      exact (mem_maximalIdeal _).2 fun hu =>
        (mem_maximalIdeal _).1 ha (isUnit_of_map_unit (algebraMap P R) a hu)
    · intro ha
      exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 ha (hu.map _)
  have h1 : ringKrullDim P ≤ ringKrullDim R := by
    have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal P)
      (maximalIdeal R)
    rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, hh]
    exact_mod_cast le_self_add
  have h2 : (maximalIdeal R).spanFinrank ≤ (maximalIdeal P).spanFinrank := by
    rw [← hm]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have h3 : ringKrullDim R ≤ (maximalIdeal R).spanFinrank :=
    ringKrullDim_le_spanFinrank_maximalIdeal R
  have hP : ((maximalIdeal P).spanFinrank : WithBot ℕ∞) = ringKrullDim P :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h4 : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim P := by
    rw [← hP]
    exact_mod_cast h2
  have hdim : ringKrullDim R = ringKrullDim P := le_antisymm (h3.trans h4) h1
  exact ⟨(isRegularLocalRing_iff R).2 (le_antisymm (h4.trans h1) h3), hdim⟩

end Foliation.Curves.LocalToGlobal
