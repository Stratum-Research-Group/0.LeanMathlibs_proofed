import Mathlib
import Foliation.AllRanks.Local.GoodLocus.NonSGClosedSubset
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodGeneralizationStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Foliation.Statement

def NilpotentPencilSpecializes : Prop :=
  ∀ (A : Type u) [CommRing A] (L Ω : Type u) [Field L] [Field Ω] [IsAlgClosed Ω] (φ : A →+* L),
    Function.Injective φ → ∀ (ψ : A →+* Ω) (s c : ℕ) (Γ : Fin s → Fin c → Fin c → A) (ξ : Fin s → L), ξ ≠ 0 →
    IsNilpotent (∑ j, ξ j • Matrix.of fun i l : Fin c => φ (Γ j i l)) →
    ∃ ξ' : Fin s → Ω, ξ' ≠ 0 ∧ IsNilpotent (∑ j, ξ' j • Matrix.of fun i l : Fin c => ψ (Γ j i l))

def NotStronglyGoodSpreads : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (P : Ideal B) [P.IsPrime], ¬ IsStronglyGood (localizeDerivationModule TT P) →
      ∃ g : B, g ∉ P ∧ ∀ (Q : Ideal B) [Q.IsPrime], P ≤ Q → g ∉ Q → ¬ IsStronglyGood (localizeDerivationModule TT Q)

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Foliation.Statement GoodLocus

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem notStronglyGoodSpreads_of_nilpotentPencilSpecializes (hNS : NilpotentPencilSpecializes.{u}) : NotStronglyGoodSpreads.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P hPi hnP
  classical
  haveI := hF
  haveI := hFin
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B

  obtain ⟨N, g, hg⟩ : ∃ (N : ℕ) (g : Fin N → B), Algebra.adjoin k (Set.range g) = ⊤ := by
    obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
    exact ⟨t.card, fun l => t.equivFin.symm l, by
      rw [← ht]; congr 1; ext z
      exact ⟨by rintro ⟨l, rfl⟩; exact (t.equivFin.symm l).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩⟩

  obtain ⟨np, pg, hpg⟩ : ∃ (np : ℕ) (pg : Fin np → B), P = Ideal.span (Set.range pg) := by
    obtain ⟨t, ht⟩ := (IsNoetherian.noetherian P : P.FG)
    exact ⟨t.card, fun l => t.equivFin.symm l, by
      rw [← ht]; congr 1; ext z
      exact ⟨fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩, by rintro ⟨l, rfl⟩; exact (t.equivFin.symm l).2⟩⟩
  have hpgP : ∀ kk, pg kk ∈ P := fun kk => by rw [hpg]; exact Ideal.subset_span ⟨kk, rfl⟩

  let δ := Module.Free.chooseBasis B TT
  let ιB := Module.Free.ChooseBasisIndex B TT

  haveI : IsRegularLocalRing (Localization.AtPrime P) := hreg P
  haveI hFP : Module.Free (Localization.AtPrime P) (localizeDerivationModule TT P) := by
    rw [localizeDerivationModule_eq_span_localizeDerivation P δ]; exact Module.Free.of_basis (Module.Basis.span (linearIndependent_localizeDerivation P δ))
  haveI hFinP : Module.Finite (Localization.AtPrime P) (localizeDerivationModule TT P) :=
    Module.Finite.iff_fg.2 (localizeDerivationModule_fg TT hFin)
  have hinvP := isInvolutive_localizeDerivationModule (p := P) TT hI
  obtain ⟨s, c, X, f, a, hd⟩ := exists_isotropyConormalData (localizeDerivationModule TT P) (localizeDerivationModule_fg TT hFin) hinvP
  obtain ⟨hXi, hfc, ha⟩ := hd
  obtain ⟨t, Y, b, X', hY, hb, hYb, hX', hX'b, ha', hspan, hind⟩ := Uniformization.exists_adapted_basis (TT := localizeDerivationModule TT P)
    (Set.range fun l => algebraMap B (Localization.AtPrime P) (g l))
    (fun Z hZ z => derivation_mem_maximalIdeal_of_generators P g hg Z (fun l => hZ _ ⟨l, rfl⟩) z) ⟨hXi, hfc, ha⟩
  choose bl hbl using hb
  set W : Fin t ⊕ Fin s → Derivation k (Localization.AtPrime P) (Localization.AtPrime P) := Sum.elim Y X' with hWdef
  have hW : ∀ v, W v ∈ localizeDerivationModule TT P := by
    rintro (i | j)
    exacts [hY i, (hX' j).1]
  have hδP : ∀ j, localizeDerivation P (δ j : Derivation k B B) ∈ localizeDerivationModule TT P := fun j => by
    rw [localizeDerivationModule_eq_span_localizeDerivation P δ]; exact Submodule.subset_span ⟨j, rfl⟩
  choose C hC using fun v => (Submodule.mem_span_range_iff_exists_fun _).1
    ((localizeDerivationModule_eq_span_localizeDerivation P δ) ▸ hW v)
  choose D hD using fun j => hspan _ (hδP j)
  have hfm : ∀ i, f i ∈ maximalIdeal (Localization.AtPrime P) := fun i => (hfc.1 i).1
  have hWf : ∀ v i, W v (f i) ∈ maximalIdeal (Localization.AtPrime P) := fun v i => (hfc.1 i).2 _ (hW v)

  have hspP : localizeDerivationModule TT P = Submodule.span (Localization.AtPrime P) (Set.range W) := by
    refine le_antisymm (fun Z hZ => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨e, he⟩ := hspan Z hZ
      rw [he]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rintro _ ⟨v, rfl⟩; exact hW v
  have hIIP : IsSingularDerivationBasis (localizeDerivationModule TT P) X' :=
    isSingularDerivationBasis_of_adapted_basis W hspP hind b (fun i l => hYb i l) (fun j l => hX'b j l) (fun j z => (hX' j).2 z)
  have hNNn : ¬ NoNilpotentIsotropyMatrix a := fun h => hnP (isStronglyGood_of_noNilpotentIsotropyMatrix ⟨hIIP, hfc, ha'⟩ h)
  obtain ⟨cv, hcv, hnil⟩ : ∃ cv : Fin s → AlgebraicClosure (ResidueField (Localization.AtPrime P)), cv ≠ 0 ∧
      IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField (Localization.AtPrime P)) (AlgebraicClosure (ResidueField (Localization.AtPrime P)))
          (residue (Localization.AtPrime P) (a j i l)))) := by
    unfold NoNilpotentIsotropyMatrix at hNNn; push_neg at hNNn; exact hNNn

  have hmm : maximalIdeal (Localization.AtPrime P) •
      (maximalIdeal (Localization.AtPrime P) : Submodule (Localization.AtPrime P) (Localization.AtPrime P)) ≤
      conormalIdeal (localizeDerivationModule TT P) := by
    intro x hx
    rw [Ideal.smul_eq_mul, ← sq] at hx
    exact isInvariantCotangentElt_of_mem_sq _ hx
  obtain ⟨tu, u, hu1, hu2, hu3⟩ := exists_basis_modulo_of_fg
    (maximalIdeal (Localization.AtPrime P) : Submodule (Localization.AtPrime P) (Localization.AtPrime P))
    (maximalIdeal (Localization.AtPrime P)) (conormalIdeal (localizeDerivationModule TT P)) le_rfl hmm (IsNoetherian.noetherian _)
  have hu1' : ∀ l, u l ∈ maximalIdeal (Localization.AtPrime P) := hu1
  have hUinj : ∀ β : Fin tu → Localization.AtPrime P,
      (∀ v, ∑ l, β l * localizeDerivation P (δ v : Derivation k B B) (u l) ∈ maximalIdeal (Localization.AtPrime P)) →
      ∀ l, β l ∈ maximalIdeal (Localization.AtPrime P) := by
    intro β hβ
    apply hu3 β
    have hv : ∀ v, localizeDerivation P (δ v : Derivation k B B) (∑ l, β l • u l) ∈
        maximalIdeal (Localization.AtPrime P) := by
      intro v
      simp only [map_sum, smul_eq_mul, Derivation.leibniz, Finset.sum_add_distrib]
      exact add_mem (hβ v) (sum_mem fun l _ => Ideal.mul_mem_right _ _ (hu1' l))
    refine ⟨sum_mem fun l _ => Ideal.mul_mem_left _ _ (hu1' l), fun Z hZ => ?_⟩
    rw [localizeDerivationModule_eq_span_localizeDerivation P δ] at hZ
    obtain ⟨e, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
    rw [sum_smul_derivation_apply]
    exact sum_mem fun v _ => Ideal.mul_mem_left _ _ (hv v)
  let Um : Matrix (Fin tu) ιB (Localization.AtPrime P) :=
    Matrix.of fun l v => localizeDerivation P (δ v : Derivation k B B) (u l)
  let Ub : Matrix (Fin tu) ιB (ResidueField (Localization.AtPrime P)) := Um.map (residue _)
  obtain ⟨Vb, hVb⟩ : ∃ Vb : Matrix ιB (Fin tu) (ResidueField (Localization.AtPrime P)), Ub * Vb = 1 := by
    have hli : LinearIndependent (ResidueField (Localization.AtPrime P)) Ub.row := by
      rw [Fintype.linearIndependent_iff]
      intro β hβ l
      choose β' hβ' using fun l => residue_surjective (β l)
      rw [← hβ', residue_eq_zero_iff]
      refine hUinj β' (fun v => ?_) l
      rw [← residue_eq_zero_iff, map_sum]
      simpa [Ub, Um, Matrix.row, ← hβ', map_mul] using congrFun hβ v
    obtain ⟨r, hr⟩ := Ub.vecMulLinear.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hli))
    refine ⟨Matrix.of fun l => r (Pi.single l 1), Matrix.ext fun i i' => ?_⟩
    have := congrFun (LinearMap.congr_fun hr (Pi.single i 1)) i'
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, pi_eq_sum_univ' (Matrix.row _ i),
      map_sum] at this
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm, Matrix.row] using this
  choose V hV using fun v l => residue_surjective (Vb v l)
  have hE : ∀ l l', (Um * Matrix.of V - 1 : Matrix (Fin tu) (Fin tu) _) l l' ∈ maximalIdeal (Localization.AtPrime P) := by
    intro l l'
    have h1 : residue (Localization.AtPrime P) ((Um * Matrix.of V) l l') = (Ub * Vb) l l' := by
      simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, hV, Ub, Matrix.map_apply]
    rw [Matrix.sub_apply, ← residue_eq_zero_iff, map_sub, h1, hVb, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

  have hpm : ∀ kk, algebraMap B (Localization.AtPrime P) (pg kk) ∈ maximalIdeal (Localization.AtPrime P) := fun kk =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 (hpgP kk)
  choose η hη using fun kk => hu2 _ (hpm kk)
  choose γ hγ using fun kk => hfc.2.1 _ (hη kk)
  have hrel : ∀ kk, algebraMap B (Localization.AtPrime P) (pg kk) - ∑ l, η kk l * u l - ∑ i, γ kk i * f i ∈
      maximalIdeal (Localization.AtPrime P) ^ 2 := fun kk => by
    simpa [smul_eq_mul] using hγ kk

  obtain ⟨d0, hd0, α, hα⟩ := exists_common_denominator P fun p : Fin s × Fin c × Fin c => a p.1 p.2.1 p.2.2

  obtain ⟨f0, hf0, hEv⟩ := EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : (Fin t ⊕ Fin s) × ιB => eventuallyAlongClosure_exists_preimage (C p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : ιB × (Fin t ⊕ Fin s) => eventuallyAlongClosure_exists_preimage (D p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun i : Fin c => eventuallyAlongClosure_exists_preimage (f i)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin s × Fin c × Fin c => eventuallyAlongClosure_exists_preimage (a p.1 p.2.1 p.2.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin s × Fin c => eventuallyAlongClosure_mem_sq (ha' p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun l : Fin tu => eventuallyAlongClosure_exists_preimage (u l)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : ιB × Fin tu => eventuallyAlongClosure_exists_preimage (V p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin np × Fin tu => eventuallyAlongClosure_exists_preimage (η p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun p : Fin np × Fin c => eventuallyAlongClosure_exists_preimage (γ p.1 p.2)) <| EventuallyAlongClosure.and inferInstance
    (EventuallyAlongClosure.all inferInstance fun kk : Fin np => eventuallyAlongClosure_mem_sq (hrel kk))
    (show EventuallyAlongClosure P fun Q _ _ => d0 ∉ Q from ⟨d0, hd0, fun Q _ _ h => h⟩)
  refine ⟨f0, hf0, fun Q hQ hPQ hn => ?_⟩
  obtain ⟨eC, eD, ef, ea, esq, eu, eV, eη, eγ, erel, hd0Q⟩ := hEv Q hQ hPQ hn
  choose C' hC' using eC
  choose D' hD' using eD
  choose f' hf' using ef
  choose a' ha'' using ea
  choose u' hu' using eu
  choose V' hV' using eV
  choose η' hη' using eη
  choose γ' hγ' using eγ
  haveI : IsRegularLocalRing (Localization.AtPrime Q) := hreg Q
  have hinvQ := isInvolutive_localizeDerivationModule (p := Q) TT hI
  let W' : Fin t ⊕ Fin s → Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q) :=
    fun v => ∑ j, C' (v, j) • localizeDerivation Q (δ j : Derivation k B B)
  have hcomp : ∀ v y, localizationMapOfLE P Q hPQ (W' v y) = W v (localizationMapOfLE P Q hPQ y) := fun v y => by
    simp only [W', sum_smul_derivation_apply, map_sum, map_mul, localizationMapOfLE_localizeDerivation, hC']
    rw [← hC v, sum_smul_derivation_apply]
  have hinj := localizationMapOfLE_injective hPQ

  have hsp : localizeDerivationModule TT Q = Submodule.span (Localization.AtPrime Q) (Set.range W') := by
    apply le_antisymm
    · rw [localizeDerivationModule_eq_span_localizeDerivation Q δ, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show localizeDerivation Q (δ j : Derivation k B B) ∈ Submodule.span (Localization.AtPrime Q) (Set.range W')
      have e : localizeDerivation Q (δ j : Derivation k B B) = ∑ v, D' (j, v) • W' v := by
        refine derivation_localization_ext Q _ _ fun x => hinj ?_
        rw [sum_smul_derivation_apply, map_sum, localizeDerivation_algebraMap, localizationMapOfLE_algebraMap]
        simp only [map_mul, hD', hcomp, localizationMapOfLE_algebraMap]
        rw [← sum_smul_derivation_apply, ← hD j, localizeDerivation_algebraMap]
      rw [e]
      exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, localizeDerivationModule_eq_span_localizeDerivation Q δ]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent (Localization.AtPrime Q) W' := by
    rw [Fintype.linearIndependent_iff]
    intro e he v
    have h0 : ∑ v, localizationMapOfLE P Q hPQ (e v) • W v = 0 := by
      refine derivation_localization_ext P _ _ fun x => ?_
      rw [sum_smul_derivation_apply, Derivation.zero_apply]
      have := congrArg (fun Z : Derivation k _ _ => localizationMapOfLE P Q hPQ (Z (algebraMap B _ x))) he
      simp only [sum_smul_derivation_apply, map_sum, map_mul, hcomp, localizationMapOfLE_algebraMap, Derivation.zero_apply, map_zero] at this
      exact this
    have := Fintype.linearIndependent_iff.1 hind (fun v => localizationMapOfLE P Q hPQ (e v)) (by simpa [W, hWdef] using h0) v
    exact hinj (by rw [this, map_zero])
  have hWb : ∀ v l, localizationMapOfLE P Q hPQ (W' v (algebraMap B _ (g (bl l)))) = W v (b l) := fun v l => by
    rw [hcomp, localizationMapOfLE_algebraMap]; exact congrArg _ (hbl l)
  have hb1 : ∀ i l, W' (.inl i) (algebraMap B _ (g (bl l))) = if i = l then 1 else 0 := fun i l => hinj (by
    rw [hWb]; simp only [W, hWdef, Sum.elim_inl, hYb]; split_ifs <;> simp)
  have hb2 : ∀ j l, W' (.inr j) (algebraMap B _ (g (bl l))) = 0 := fun j l => hinj (by
    rw [hWb]; simp only [W, hWdef, Sum.elim_inr, hX'b, map_zero])
  have hXQ : ∀ j z, W' (.inr j) z ∈ maximalIdeal (Localization.AtPrime Q) := fun j =>
    derivation_mem_maximalIdeal_of_generators Q g hg _ fun l => mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hcomp, localizationMapOfLE_algebraMap]; exact (hX' j).2 _)
  have he5 : ∀ i, f' i ∈ maximalIdeal (Localization.AtPrime Q) := fun i =>
    mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hf']; exact hfm i)
  have he6 : ∀ v i, W' v (f' i) ∈ maximalIdeal (Localization.AtPrime Q) := fun v i =>
    mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hcomp, hf']; exact hWf v i)
  have he7 : ∀ j i, W' (.inr j) (f' i) - ∑ l, a' (j, i, l) * f' l ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 :=
    fun j i => esq (j, i) _ (by
      simp only [map_sub, map_sum, map_mul, hcomp, hf', ha'']
      rfl)
  have hIIQ : IsSingularDerivationBasis (localizeDerivationModule TT Q) (fun j => W' (.inr j)) :=
    isSingularDerivationBasis_of_adapted_basis W' hsp hli (fun l => algebraMap B _ (g (bl l))) hb1 hb2 hXQ
  have hfQ : ∀ i, IsInvariantCotangentElt (localizeDerivationModule TT Q) (f' i) := fun i => ⟨he5 i, fun Z hZ => by
    rw [hsp] at hZ
    obtain ⟨ce, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hZ
    rw [sum_smul_derivation_apply]; exact Ideal.sum_mem _ fun v _ => Ideal.mul_mem_left _ _ (he6 v i)⟩

  have hu'm : ∀ l, u' l ∈ maximalIdeal (Localization.AtPrime Q) := fun l =>
    mem_maximalIdeal_of_localizationMapOfLE_mem hPQ (by rw [hu']; exact hu1' l)
  let Um' : Matrix (Fin tu) ιB (Localization.AtPrime Q) :=
    Matrix.of fun l v => localizeDerivation Q (δ v : Derivation k B B) (u' l)
  let Vm' : Matrix ιB (Fin tu) (Localization.AtPrime Q) := Matrix.of fun v l => V' (v, l)
  have hE' : ∀ l l', (Um' * Vm' - 1 : Matrix (Fin tu) (Fin tu) _) l l' ∈ maximalIdeal (Localization.AtPrime Q) := by
    intro l l'
    refine mem_maximalIdeal_of_localizationMapOfLE_mem hPQ ?_
    have e : localizationMapOfLE P Q hPQ ((Um' * Vm' - 1 : Matrix (Fin tu) (Fin tu) _) l l') =
        (Um * Matrix.of V - 1 : Matrix (Fin tu) (Fin tu) _) l l' := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, map_sub, map_sum, map_mul, Um', Vm', Um,
        Matrix.of_apply, localizationMapOfLE_localizeDerivation, hu', hV']
      split_ifs <;> simp
    rw [e]; exact hE l l'
  have hrelQ : ∀ kk, algebraMap B (Localization.AtPrime Q) (pg kk) - ∑ l, η' (kk, l) * u' l -
      ∑ i, γ' (kk, i) * f' i ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := fun kk =>
    erel kk _ (by simp only [map_sub, map_sum, map_mul, localizationMapOfLE_algebraMap, hη', hu', hγ', hf'])
  have hcov : ∀ j h, IsInvariantCotangentElt (localizeDerivationModule TT Q) h → ∃ bb : Fin c → Localization.AtPrime Q,
      W' (.inr j) h - ∑ i, bb i * f' i ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
    intro j h hh
    have hzc : IsInvariantCotangentElt (localizeDerivationModule TT Q) (W' (.inr j) h) := isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinvQ (hIIQ.1 j) hh
    have hzP : W' (.inr j) h ∈ P.map (algebraMap B (Localization.AtPrime Q)) :=
      mem_map_atPrime_of_iota_mem hPQ (by rw [hcomp]; exact (hX' j).2 _)
    rw [hpg, Ideal.map_span, ← Set.range_comp] at hzP
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzP
    let ζ : Fin tu → Localization.AtPrime Q := fun l => ∑ kk, β kk * η' (kk, l)
    let α' : Fin c → Localization.AtPrime Q := fun i => ∑ kk, β kk * γ' (kk, i)
    have hs1 : ∑ kk, β kk * ∑ l, η' (kk, l) * u' l = ∑ l, ζ l * u' l := by
      simp only [ζ, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    have hs2 : ∑ kk, β kk * ∑ i, γ' (kk, i) * f' i = ∑ i, α' i * f' i := by
      simp only [α', Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    have e : ∑ kk, β kk * (algebraMap B (Localization.AtPrime Q) (pg kk) - ∑ l, η' (kk, l) * u' l -
        ∑ i, γ' (kk, i) * f' i) = W' (.inr j) h - ∑ l, ζ l * u' l - ∑ i, α' i * f' i := by
      rw [← hs1, ← hs2, ← hβ]
      simp only [mul_sub, Finset.sum_sub_distrib, smul_eq_mul, Function.comp_apply]
    have hrem : W' (.inr j) h - ∑ l, ζ l * u' l - ∑ i, α' i * f' i ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 :=
      e ▸ Ideal.sum_mem _ fun kk _ => Ideal.mul_mem_left _ _ (hrelQ kk)
    have hcc : ∑ l, ζ l * u' l ∈ conormalIdeal (localizeDerivationModule TT Q) := by
      have e2 : ∑ l, ζ l * u' l = (W' (.inr j) h - ∑ i, α' i * f' i) -
          (W' (.inr j) h - ∑ l, ζ l * u' l - ∑ i, α' i * f' i) := by ring
      rw [e2]
      refine sub_mem (sub_mem hzc (sum_mem fun i _ => ?_)) (isInvariantCotangentElt_of_mem_sq _ hrem)
      exact (conormalIdeal (localizeDerivationModule TT Q)).smul_mem (α' i) (hfQ i)
    have hζ : ∀ v, ∑ l, ζ l * Um' l v ∈ maximalIdeal (Localization.AtPrime Q) := by
      intro v
      have h1 := hcc.2 _ (show localizeDerivation Q (δ v : Derivation k B B) ∈ localizeDerivationModule TT Q by
        rw [localizeDerivationModule_eq_span_localizeDerivation Q δ]; exact Submodule.subset_span ⟨v, rfl⟩)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h1
      have h2 : ∑ l, u' l * localizeDerivation Q (δ v : Derivation k B B) (ζ l) ∈ maximalIdeal (Localization.AtPrime Q) :=
        sum_mem fun l _ => Ideal.mul_mem_right _ _ (hu'm l)
      have := sub_mem h1 h2
      rwa [add_sub_cancel_right] at this
    have hζm := mem_maximalIdeal_of_rightInverse_mod Um' Vm' hE' ζ hζ
    have hζu : ∑ l, ζ l * u' l ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
      rw [sq]; exact sum_mem fun l _ => Ideal.mul_mem_mul (hζm l) (hu'm l)
    refine ⟨α', ?_⟩
    have e3 : W' (.inr j) h - ∑ i, α' i * f' i =
        (W' (.inr j) h - ∑ l, ζ l * u' l - ∑ i, α' i * f' i) + ∑ l, ζ l * u' l := by ring
    rw [e3]; exact add_mem hrem hζu

  let ψP : Localization.AtPrime P →+* AlgebraicClosure (ResidueField (Localization.AtPrime P)) :=
    (algebraMap _ _).comp (residue _)
  let ψQ : Localization.AtPrime Q →+* AlgebraicClosure (ResidueField (Localization.AtPrime Q)) :=
    (algebraMap _ _).comp (residue _)
  have hψP0 : ∀ x : B, ψP (algebraMap B _ x) = 0 ↔ x ∈ P := fun x => by
    simp only [ψP, RingHom.comp_apply, map_eq_zero]; exact residueOfPrime_eq_zero_iff P x
  have hψQ0 : ∀ x : B, ψQ (algebraMap B _ x) = 0 ↔ x ∈ Q := fun x => by
    simp only [ψQ, RingHom.comp_apply, map_eq_zero]; exact residueOfPrime_eq_zero_iff Q x
  let φ : B ⧸ P →+* AlgebraicClosure (ResidueField (Localization.AtPrime P)) :=
    Ideal.Quotient.lift P (ψP.comp (algebraMap B _)) fun x hx => (hψP0 x).2 hx
  let ψ' : B ⧸ P →+* AlgebraicClosure (ResidueField (Localization.AtPrime Q)) :=
    Ideal.Quotient.lift P (ψQ.comp (algebraMap B _)) fun x hx => (hψQ0 x).2 (hPQ hx)
  have hφinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hψP0 x).1 hy)
  let Γ : Fin s → Fin c → Fin c → B ⧸ P := fun j i l => Ideal.Quotient.mk P (α (j, i, l))
  have hΓP : ∑ j, cv j • Matrix.of (fun i l : Fin c => φ (Γ j i l)) = ψP (algebraMap B _ d0) •
      ∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField (Localization.AtPrime P)) (AlgebraicClosure (ResidueField (Localization.AtPrime P)))
          (residue (Localization.AtPrime P) (a j i l))) := by
    ext i l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, φ, Γ,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hα (j, i, l), map_mul]
    simp only [ψP, RingHom.comp_apply]; ring
  obtain ⟨ξ', hξ', hnilQ⟩ := hNS (B ⧸ P) _ _ φ hφinj ψ' s c Γ cv hcv (by
    rw [hΓP]; obtain ⟨n, hn⟩ := hnil; exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩)
  have hαQ : ∀ j i l, algebraMap B (Localization.AtPrime Q) (α (j, i, l)) =
      algebraMap B _ d0 * a' (j, i, l) := fun j i l => by
    apply hinj
    rw [map_mul, localizationMapOfLE_algebraMap, localizationMapOfLE_algebraMap, ha'']
    exact hα (j, i, l)
  have hd0ne : ψQ (algebraMap B _ d0) ≠ 0 := fun h => hd0Q ((hψQ0 d0).1 h)
  have hΓQ : ∑ j, ξ' j • Matrix.of (fun i l : Fin c => ψ' (Γ j i l)) = ψQ (algebraMap B _ d0) •
      ∑ j, ξ' j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField (Localization.AtPrime Q)) (AlgebraicClosure (ResidueField (Localization.AtPrime Q)))
          (residue (Localization.AtPrime Q) (a' (j, i, l)))) := by
    ext i l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, ψ', Γ,
      Ideal.Quotient.lift_mk, RingHom.comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hαQ j i l, map_mul]
    simp only [ψQ, RingHom.comp_apply]; ring
  refine not_isStronglyGood_of_partial_witness hinvQ hIIQ hfQ (a := fun j i l => a' (j, i, l)) he7 hcov ξ' hξ' ?_
  rw [hΓQ] at hnilQ
  obtain ⟨n, hn⟩ := hnilQ
  refine ⟨n, ?_⟩
  rw [smul_pow, smul_eq_zero] at hn
  exact hn.resolve_left (pow_ne_zero _ hd0ne)

theorem stronglyGoodConstantOnDenseOpen_of_notStronglyGoodSpreads (h : NotStronglyGoodSpreads.{u}) : StronglyGoodConstantOnDenseOpen.{u} := by
  intro k _ _ _ B _ _ _ _ hreg TT hF hFin hI P _
  by_cases hP : IsStronglyGood (localizeDerivationModule TT P)
  · obtain ⟨f, hf, hall⟩ := @stronglyGoodSpreadsAlongClosure k _ _ _ B _ _ _ _ hreg TT hF hFin hI P _ hP
    exact ⟨1, fun h1 => (‹P.IsPrime›).ne_top ((Ideal.eq_top_iff_one _).2 h1), fun h' => absurd hP h',
      fun _ => ⟨f, hf, fun Q _ hPQ _ hfQ => hall Q hPQ hfQ⟩⟩
  · obtain ⟨g, hg, hall⟩ := h k B hreg TT hF hFin hI P hP
    exact ⟨g, hg, fun _ => hall, fun h' => absurd h' hP⟩

theorem stronglyGoodConstantOnDenseOpen_of_nilpotentPencilSpecializes (hNS : NilpotentPencilSpecializes.{u}) : StronglyGoodConstantOnDenseOpen.{u} := stronglyGoodConstantOnDenseOpen_of_notStronglyGoodSpreads (notStronglyGoodSpreads_of_nilpotentPencilSpecializes hNS)

end Foliation.AllRanks.Local.GoodLocus
