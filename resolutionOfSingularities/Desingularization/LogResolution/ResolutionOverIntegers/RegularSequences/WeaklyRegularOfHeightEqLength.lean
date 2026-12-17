import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.CycleRationalEquivalenceDefs
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.RegularSequenceOfLength
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.AssociatedPrimesCoheight
import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.RegularSequenceOfMaximalIdealGenerators
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

universe u

open IsLocalRing RingTheory.Sequence Pointwise

section

variable {R : Type u} [CommRing R]

lemma zeroLocus_asIdeal_eq_Ici (P : PrimeSpectrum R) :
    PrimeSpectrum.zeroLocus (P.asIdeal : Set R) = Set.Ici P := by
  ext q
  simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe]
  rfl

lemma coheight_eq_ringKrullDim_quotient (P : PrimeSpectrum R) :
    (Order.coheight P : WithBot ℕ∞) = ringKrullDim (R ⧸ P.asIdeal) := by
  rw [ringKrullDim_quotient, zeroLocus_asIdeal_eq_Ici, Order.coheight_eq_krullDim_Ici]

lemma ringKrullDim_quotient_le_sub_of_le_height (I : Ideal R) (d n : ℕ) (hd : ringKrullDim R = d)
    (hn : ∀ q : PrimeSpectrum R, I ≤ q.asIdeal → (n : ℕ∞) ≤ q.asIdeal.height) :
    ringKrullDim (R ⧸ I) ≤ ((d - n : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_quotient, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun q => ?_
  have h1 : Order.coheight q ≤ Order.coheight (q : PrimeSpectrum R) :=
    Order.coheight_le_coheight_apply_of_strictMono Subtype.val (fun a b h => h) q
  have hne : Nonempty (PrimeSpectrum R) := ⟨q.1⟩
  have h2 : Order.height (q : PrimeSpectrum R) + Order.coheight (q : PrimeSpectrum R) ≤ (d : ℕ∞) := by
    have h0 := Order.krullDim_eq_iSup_height_add_coheight_of_nonempty (α := PrimeSpectrum R)
    have h0' : ((⨆ a : PrimeSpectrum R, Order.height a + Order.coheight a : ℕ∞) : WithBot ℕ∞) =
        ((d : ℕ∞) : WithBot ℕ∞) := by
      rw [← h0]; exact hd
    have h3 := le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) q.1
    exact h3.trans (WithBot.coe_le_coe.mp h0'.le)
  have h5 : (n : ℕ∞) ≤ Order.height (q : PrimeSpectrum R) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact hn q.1 q.2
  have h6 : (n : ℕ∞) + Order.coheight (q : PrimeSpectrum R) ≤ d :=
    le_trans (add_le_add_left h5 _) h2
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℕ∞) = Order.coheight (q : PrimeSpectrum R) := by
    refine ENat.ne_top_iff_exists.mp ?_
    intro h
    rw [h] at h6
    simp at h6
  rw [← hc] at h6 h1
  have h7 : n + c ≤ d := by exact_mod_cast h6
  have h8 : Order.coheight q ≤ ((d - n : ℕ) : ℕ∞) := h1.trans (by exact_mod_cast (by omega : c ≤ d - n))
  have h9 := WithBot.coe_le_coe.mpr h8
  exact h9.trans_eq rfl

end

theorem isWeaklyRegular_take_of_height_ofList_eq_length (R : Type u) [CommRing R] [IsRegularLocalRing R] (xs : List R)
    (hm : ∀ x ∈ xs, x ∈ maximalIdeal R) (ht : (Ideal.ofList xs).height = xs.length) :
    ∀ k ≤ xs.length, IsWeaklyRegular R (xs.take k) := by
  set d := (maximalIdeal R).spanFinrank with hd_def
  have hd : ringKrullDim R = d := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hJm : Ideal.ofList xs ≤ maximalIdeal R := Ideal.span_le.mpr (fun x hx => hm x hx)
  have htd : xs.length ≤ d := by
    have := Ideal.height_le_ringKrullDim_of_ne_top
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJm)
    rw [ht, hd] at this
    exact_mod_cast this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hkl : k < xs.length := by omega
    have hwk := ih (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem hkl, Option.toList_some,
      isWeaklyRegular_append_iff]
    refine ⟨hwk, ?_⟩
    rw [isWeaklyRegular_singleton_iff]
    by_contra hnr
    set l := xs.take k with hl
    set y := xs[k] with hy
    have hy' : y ∈ ⋃ p ∈ associatedPrimes R (R ⧸ (Ideal.ofList l • ⊤ : Submodule R R)), (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R]
      exact hnr
    obtain ⟨P, hP, hyP⟩ := Set.mem_iUnion₂.mp hy'
    have hlm : ∀ r ∈ l, r ∈ maximalIdeal R := fun r hr => hm r (List.mem_of_mem_take hr)
    have hlk : l.length = k := by simp [hl]; omega
    have hD : HasRegularSequenceOfLength (R := R) R ((d - k) + l.length) := by
      rw [hlk, Nat.sub_add_cancel (by omega)]
      exact hasRegularSequenceOfLength_self_of_spanFinrank_eq d R rfl
    obtain ⟨ss, hss, hssm, hssr⟩ := hasRegularSequenceOfLength_quotient_ofList_smul_top (d - k) l R hlm hwk hD
    have hlow := length_le_coheight_of_mem_associatedPrimes ss _ hssm hssr.toIsWeaklyRegular P hP
    rw [hss] at hlow
    have hlP : Ideal.ofList l ≤ P := by
      obtain ⟨_, w, hw⟩ := (isAssociatedPrime_iff).mp hP
      intro a ha
      rw [hw, Submodule.mem_colon_singleton, Submodule.mem_bot]
      obtain ⟨w0, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    set S := xs.drop (k + 1) with hS
    have hxs : xs = l ++ y :: S := by
      rw [hl, hS, hy, ← List.drop_eq_getElem_cons hkl, List.take_append_drop]
    have hPp : P.IsPrime := hP.isPrime
    have hJle : ∀ q : PrimeSpectrum R, P ⊔ Ideal.ofList S ≤ q.asIdeal →
        (xs.length : ℕ∞) ≤ q.asIdeal.height := by
      intro q hq
      rw [← ht]
      refine Ideal.height_mono ?_
      refine Ideal.span_le.mpr fun x hx => ?_
      have hx' : x ∈ l ++ y :: S := hxs ▸ hx
      apply hq
      rcases List.mem_append.mp hx' with h | h
      · exact Ideal.mem_sup_left (hlP (Ideal.subset_span h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Ideal.mem_sup_left hyP
        · exact Ideal.mem_sup_right (Ideal.subset_span h)
    have hup1 := ringKrullDim_quotient_le_sub_of_le_height (P ⊔ Ideal.ofList S) d xs.length hd hJle
    have hPtop : P ≠ ⊤ := hPp.ne_top
    have : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPtop
    have : IsLocalRing (R ⧸ P) := .of_surjective' _ Ideal.Quotient.mk_surjective
    set I' := (Ideal.ofList S).map (Ideal.Quotient.mk P) with hI'
    have hSm : Ideal.ofList S ≤ maximalIdeal R := Ideal.span_le.mpr fun x hx =>
      hm x (List.mem_of_mem_drop hx)
    have hI'jac : I' ≤ Ring.jacobson (R ⧸ P) := by
      rw [ringJacobson_eq_maximalIdeal, Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.maximalIdeal_quotient_eq_map]
      exact Ideal.map_mono hSm
    have hup2 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I' hI'jac
    have heq := ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup P (Ideal.ofList S))
    have hsf : I'.spanFinrank ≤ S.length := by
      classical
      rw [hI', Ideal.map_ofList]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (List.finite_toSet _)).trans ?_
      rw [← List.coe_toFinset, Set.ncard_coe_finset]
      exact (List.toFinset_card_le _).trans (by simp)
    have hSl : S.length = xs.length - (k + 1) := by simp [hS]
    have hc := coheight_eq_ringKrullDim_quotient (⟨P, hPp⟩ : PrimeSpectrum R)
    have key : (((d - k : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
        ((d - xs.length : ℕ) : WithBot ℕ∞) + ((I'.spanFinrank : ℕ) : WithBot ℕ∞) := by
      calc (((d - k : ℕ) : ℕ∞) : WithBot ℕ∞)
          ≤ (Order.coheight (⟨P, hPp⟩ : PrimeSpectrum R) : WithBot ℕ∞) := WithBot.coe_le_coe.mpr hlow
        _ = ringKrullDim (R ⧸ P) := hc
        _ ≤ _ := hup2
        _ ≤ _ := by
          rw [heq]
          exact add_le_add_left hup1 _
    have key3 : (((d - k : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
        (((d - xs.length + I'.spanFinrank : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      refine key.trans (le_of_eq ?_)
      rw [Nat.cast_add (R := ℕ∞), WithBot.coe_add]
      rfl
    have key2 := WithBot.coe_le_coe.mp key3
    have key' : d - k ≤ (d - xs.length) + I'.spanFinrank := Nat.cast_le.mp key2
    omega

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IsWeaklyRegularOfHeightOfListEqLength

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

universe u

theorem isWeaklyRegularOfHeightOfListEqLength : IsWeaklyRegularOfHeightOfListEqLength.{u} := by
  intro R _ _ xs hm ht
  simpa using IsWeaklyRegularOfHeightOfListEqLength.isWeaklyRegular_take_of_height_ofList_eq_length R xs hm ht xs.length le_rfl

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

end
