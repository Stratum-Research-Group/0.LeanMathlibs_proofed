import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
open IsLocalRing TensorProduct KaehlerDifferential

universe u

namespace Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras

section

variable {P S : Type u} [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [CommRing S]
  [IsRegularLocalRing S] (φ : P →+* S) (hφ : Function.Surjective φ)
include hφ

theorem comap_maximalIdeal_eq : (maximalIdeal S).comap φ = maximalIdeal P := by
  have hmax : ((maximalIdeal S).comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
  exact IsLocalRing.eq_maximalIdeal hmax

theorem ker_le_maximalIdeal : RingHom.ker φ ≤ maximalIdeal P := by
  intro x hx
  rw [← comap_maximalIdeal_eq φ hφ, Ideal.mem_comap, (RingHom.mem_ker).1 hx]
  exact zero_mem _

theorem eq_ker_of_le_of_card_le (J : Ideal P) (hJ : J ≤ RingHom.ker φ) (G : Finset P)
    (hG : G.card ≤ (maximalIdeal S).spanFinrank) (hGm : (G : Set P) ⊆ maximalIdeal P)
    (hmG : maximalIdeal P ≤ Ideal.span (G : Set P) ⊔ J) : J = RingHom.ker φ := by
  classical
  have hJm : J ≤ maximalIdeal P := hJ.trans (ker_le_maximalIdeal φ hφ)
  have hJtop : J ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal P).ne_top (top_le_iff.1 (h ▸ hJm))
  haveI : Nontrivial (P ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
  let π : P →+* P ⧸ J := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  haveI : IsLocalRing (P ⧸ J) := IsLocalRing.of_surjective' π hπ
  let ψ : P ⧸ J →+* S := Ideal.Quotient.lift J φ (fun a ha => hJ ha)
  have hψ : Function.Surjective ψ := Ideal.Quotient.lift_surjective_of_surjective J _ hφ
  have hmQ : maximalIdeal (P ⧸ J) = Ideal.span ((G.image π : Finset (P ⧸ J)) : Set (P ⧸ J)) := by
    have h1 : (maximalIdeal (P ⧸ J)).comap π = maximalIdeal P :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π hπ)
    have h2 : maximalIdeal (P ⧸ J) = (maximalIdeal P).map π := by
      rw [← h1, Ideal.map_comap_of_surjective π hπ]
    rw [Finset.coe_image, ← Ideal.map_span, h2]
    apply le_antisymm
    · calc (maximalIdeal P).map π ≤ (Ideal.span (G : Set P) ⊔ J).map π := Ideal.map_mono hmG
        _ = (Ideal.span (G : Set P)).map π ⊔ J.map π := Ideal.map_sup _ _ _
        _ = (Ideal.span (G : Set P)).map π := by
          rw [show J.map π = ⊥ from Ideal.map_quotient_self J, sup_bot_eq]
    · exact Ideal.map_mono ((Ideal.span_le).2 hGm)
  have hcardQ : Submodule.spanFinrank (maximalIdeal (P ⧸ J)) ≤ G.card := by
    rw [hmQ]
    exact (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le
      _).trans Finset.card_image_le
  have hQS : (Submodule.spanFinrank (maximalIdeal (P ⧸ J)) : WithBot ℕ∞) ≤
      (Submodule.spanFinrank (maximalIdeal S) : WithBot ℕ∞) := by
    exact_mod_cast hcardQ.trans hG
  have hdimS : ringKrullDim S ≤ ringKrullDim (P ⧸ J) := ringKrullDim_le_of_surjective ψ hψ
  have hregS : ((Submodule.spanFinrank (maximalIdeal S) : ℕ) : WithBot ℕ∞) = ringKrullDim S :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  haveI hregQ : IsRegularLocalRing (P ⧸ J) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hQS.trans (hregS ▸ hdimS))
  have hker : RingHom.ker ψ = ⊥ := by
    by_contra hne
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hyn : y ∈ nonZeroDivisors (P ⧸ J) := mem_nonZeroDivisors_of_ne_zero hy0
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hyn
    have hvan : ∀ a ∈ Ideal.span ({y} : Set (P ⧸ J)), ψ a = 0 := by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, (RingHom.mem_ker).1 hy, mul_zero]
    have h2 : ringKrullDim S ≤ ringKrullDim ((P ⧸ J) ⧸ Ideal.span ({y} : Set (P ⧸ J))) :=
      ringKrullDim_le_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ hvan hψ)
    have h3 : ringKrullDim (P ⧸ J) ≤ ringKrullDim S := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := P ⧸ J), ← hregS]
      exact hQS
    have h2' : ringKrullDim S + 1 ≤ ringKrullDim ((P ⧸ J) ⧸ Ideal.span ({y} : Set (P ⧸ J))) + 1 := by
      gcongr
    have h4 : ringKrullDim S + 1 ≤ ringKrullDim S := h2'.trans (h1.trans h3)
    rw [← hregS] at h4
    have h5 : (Submodule.spanFinrank (maximalIdeal S) + 1 : ℕ) ≤
        Submodule.spanFinrank (maximalIdeal S) := by
      exact_mod_cast h4
    omega
  have hcomp : ψ.comp π = φ := Ideal.Quotient.lift_comp_mk J φ _
  calc J = RingHom.ker π := (Ideal.mk_ker).symm
    _ = (⊥ : Ideal (P ⧸ J)).comap π := RingHom.ker_eq_comap_bot π
    _ = (RingHom.ker ψ).comap π := by rw [hker]
    _ = RingHom.ker φ := by rw [RingHom.comap_ker, hcomp]

theorem ker_inf_maximalIdeal_sq_le : RingHom.ker φ ⊓ maximalIdeal P ^ 2 ≤ maximalIdeal P * RingHom.ker φ := by
  classical
  set K := RingHom.ker φ with hKdef
  obtain ⟨s, hscard, hsspan⟩ :=
    Submodule.FG.exists_span_set_encard_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal S))
  have hsfin : s.Finite := Set.finite_of_encard_eq_coe hscard
  let G : Finset P := hsfin.toFinset.image (Function.surjInv hφ)
  have hφG : φ '' (G : Set P) = s := by
    simp only [G, Finset.coe_image, Set.Finite.coe_toFinset, Set.image_image,
      Function.surjInv_eq hφ, Set.image_id']
  have hGcard : G.card ≤ (maximalIdeal S).spanFinrank := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    have h : (hsfin.toFinset : Set S).encard = hsfin.toFinset.card :=
      Set.encard_coe_eq_coe_finsetCard _
    rw [Set.Finite.coe_toFinset, hscard] at h
    exact_mod_cast h.symm
  have hmapG : (Ideal.span (G : Set P)).map φ = maximalIdeal S := by
    rw [Ideal.map_span, hφG]
    exact hsspan
  have hGm : (G : Set P) ⊆ maximalIdeal P := by
    intro g hg
    rw [← comap_maximalIdeal_eq φ hφ, SetLike.mem_coe, Ideal.mem_comap, ← hmapG]
    exact Ideal.mem_map_of_mem φ (Ideal.subset_span hg)
  have hmGK : maximalIdeal P ≤ Ideal.span (G : Set P) ⊔ K := by
    rw [← comap_maximalIdeal_eq φ hφ, ← hmapG, Ideal.comap_map_of_surjective φ hφ,
      ← RingHom.ker_eq_comap_bot]
  obtain ⟨T, hTcard, hTspan⟩ :=
    Submodule.FG.exists_span_set_encard_eq_spanFinrank (IsNoetherian.noetherian K)
  have hTfin : T.Finite := Set.finite_of_encard_eq_coe hTcard
  set Tf := hTfin.toFinset with hTf
  have hTfcard : Tf.card = K.spanFinrank := by
    have h : (Tf : Set P).encard = Tf.card := Set.encard_coe_eq_coe_finsetCard _
    rw [hTf, Set.Finite.coe_toFinset, hTcard] at h
    exact_mod_cast h.symm
  have hTspan' : Ideal.span (Tf : Set P) = K := by
    rw [hTf, Set.Finite.coe_toFinset]
    exact hTspan
  have hTK : ∀ t ∈ Tf, t ∈ K := fun t ht => hTspan' ▸ Ideal.subset_span ht
  rintro x ⟨hxK, hxm2⟩
  by_contra hx
  rw [← hTspan'] at hxK
  obtain ⟨f, -, hfx⟩ := Submodule.mem_span_finset.1 hxK
  have hex : ∃ t0 ∈ Tf, f t0 ∉ maximalIdeal P := by
    by_contra hall
    push Not at hall
    apply hx
    rw [← hfx]
    exact Ideal.sum_mem _ fun t ht => Ideal.mul_mem_mul (hall t ht) (hTK t ht)
  obtain ⟨t0, ht0, hft0⟩ := hex
  have hu : IsUnit (f t0) := by
    by_contra h
    exact hft0 ((IsLocalRing.mem_maximalIdeal _).2 h)
  let J : Ideal P := Ideal.span ((Tf.erase t0 : Finset P) : Set P)
  have hJK : J ≤ K := Ideal.span_le.2 fun t ht => hTK t (Finset.mem_of_mem_erase ht)
  have hKJx : K ≤ J ⊔ Ideal.span {x} := by
    rw [← hTspan', Ideal.span_le]
    intro t ht
    by_cases htt : t = t0
    · subst htt
      have hsum : f t • t + ∑ a ∈ Tf.erase t, f a • a = x :=
        (Finset.add_sum_erase Tf (fun a => f a • a) ht).trans hfx
      have hft : f t • t ∈ J ⊔ Ideal.span {x} := by
        rw [eq_sub_of_add_eq hsum]
        exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
          (Ideal.mem_sup_left (Ideal.sum_mem _ fun a ha => J.smul_mem (f a) (Ideal.subset_span ha)))
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have h := Ideal.mul_mem_left _ v hft
      rwa [smul_eq_mul, ← mul_assoc, hv, one_mul] at h
    · exact Ideal.mem_sup_left (Ideal.subset_span (Finset.mem_erase.2 ⟨htt, ht⟩))
  have hxmm : x ∈ maximalIdeal P • maximalIdeal P := by
    rw [Ideal.smul_eq_mul, ← sq]
    exact hxm2
  have hmle : maximalIdeal P ≤ (Ideal.span (G : Set P) ⊔ J) ⊔ maximalIdeal P • maximalIdeal P := by
    calc maximalIdeal P ≤ Ideal.span (G : Set P) ⊔ K := hmGK
      _ ≤ Ideal.span (G : Set P) ⊔ (J ⊔ Ideal.span {x}) := sup_le_sup_left hKJx _
      _ ≤ (Ideal.span (G : Set P) ⊔ J) ⊔ maximalIdeal P • maximalIdeal P := by
        rw [← sup_assoc]
        refine sup_le_sup_left ?_ _
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hxmm
  have hmle' : maximalIdeal P ≤ Ideal.span (G : Set P) ⊔ J :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) hmle
  have hJeq : J = K := eq_ker_of_le_of_card_le φ hφ J hJK G hGcard hGm hmle'
  have hle : K.spanFinrank ≤ (Tf.erase t0).card := by
    rw [← hJeq]
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _
  rw [Finset.card_erase_of_mem ht0, hTfcard] at hle
  have hpos := Finset.card_pos.2 ⟨t0, ht0⟩
  rw [hTfcard] at hpos
  omega

end

end Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras
