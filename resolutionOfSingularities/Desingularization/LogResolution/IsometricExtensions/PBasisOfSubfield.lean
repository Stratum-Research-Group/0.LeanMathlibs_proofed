import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinationSubfield
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree

universe u
namespace Desingularization.LogResolution.FiberSystems.PBasisOfSubfield

variable (p : ℕ) [hp : Fact p.Prime]

theorem isPBasis_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {t : ι → R} (h : IsPBasis p t) : IsPBasis p (fun i => e (t i)) := by
  have hmon : ∀ I, pMonomial p (fun i => e (t i)) I = e (pMonomial p t I) := fun I => by
    simp [pMonomial, map_prod, map_pow]
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, ?_⟩
  · have h1 := congrArg e ha
    rw [e.apply_symm_apply] at h1
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon, map_mul, map_pow]
  · intro b hb
    have hb' : e.symm f = ∑ I, pMonomial p t I * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, map_mul, map_pow, e.symm_apply_apply]
    have h2 := hu _ hb'
    funext I
    have h3 := congrFun h2 I
    rw [← h3, e.apply_symm_apply]

theorem isPBasis_iff_isPBasis_of_charP {K : Type u} [Field K] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) :
    Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis t ↔ IsPBasis p t := by
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis IsPBasis pMonomial
  rw [ringExpChar.eq K p]

theorem exists_isPBasis_of_pow_mem {K : Type u} [Field K] [CharP K p] {n : ℕ} (t : Fin n → K) (ht : IsPBasis p t)
    (M : Subfield K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M) : ∃ t' : Fin n → M, IsPBasis p t' := by
  classical
  set φ : K →+* K := iterateFrobenius K p a with hφ
  set F : Subfield K := φ.fieldRange with hF
  have hφx : ∀ x, φ x = x ^ p ^ a := fun x => by rw [hφ, iterateFrobenius_def]
  have hRangeLe : F ≤ M := by rintro _ ⟨x, rfl⟩; rw [hφx]; exact hM x
  let f0 : K →+* F := φ.rangeRestrictField
  have hf0 : Function.Bijective f0 := by
    refine ⟨fun x y h => φ.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  let e : K ≃+* F := RingEquiv.ofBijective f0 hf0
  have htF : IsPBasis p (fun i => e (t i)) := isPBasis_map_ringEquiv p e ht
  haveI : CharP F p := (RingHom.charP_iff_charP (algebraMap F K) p).2 inferInstance
  obtain ⟨hFd, hFr⟩ := finrank_frobeniusFieldRange_of_isPBasis p (fun i => e (t i)) htF
  rw [Fintype.card_fin] at hFr
  have hpowF : ∀ g : K, g ^ p ^ a ∈ F := fun g => ⟨g, hφx g⟩
  set N' : IntermediateField F K := IntermediateField.adjoin F (Set.range t) with hN'
  have htN : ∀ i, t i ∈ N' := fun i => IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  have step : ∀ c, (∀ g : K, g ^ p ^ (c + 1) ∈ N') → ∀ g : K, g ^ p ^ c ∈ N' := by
    intro c hc g
    obtain ⟨b, hb, -⟩ := ht g
    rw [hb, sum_pow_char_pow]
    refine sum_mem fun I _ => ?_
    rw [mul_pow]
    refine mul_mem (pow_mem (prod_mem fun i _ => pow_mem (htN i) _) _) ?_
    rw [← pow_mul, ← pow_succ']
    exact hc (b I)
  have hall : ∀ c, c ≤ a → ∀ g : K, g ^ p ^ (a - c) ∈ N' := by
    intro c
    induction c with
    | zero =>
      intro _ g
      have h0 := N'.algebraMap_mem (⟨_, hpowF g⟩ : F)
      simp only [Nat.sub_zero]
      exact h0
    | succ c ih =>
      intro hc g
      have h1 := ih (Nat.le_of_succ_le hc)
      have e' : a - c = (a - (c + 1)) + 1 := by omega
      rw [e'] at h1
      exact step _ h1 g
  have htop : N' = ⊤ := by
    rw [eq_top_iff]; intro g _
    simpa using hall a le_rfl g
  have hint : ∀ x ∈ Set.range t, IsIntegral F x := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Polynomial.X ^ (p ^ a) - Polynomial.C ⟨t i ^ p ^ a, hpowF (t i)⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; exact sub_self _⟩
  haveI hfdN := IntermediateField.finiteDimensional_adjoin hint
  rw [← hN', htop] at hfdN
  haveI : FiniteDimensional F K :=
    (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv.finiteDimensional
  let Mi : IntermediateField F K :=
    { M with algebraMap_mem' := fun c => hRangeLe c.2 }
  haveI : CharP Mi p := (RingHom.charP_iff_charP (algebraMap Mi K) p).2 inferInstance
  haveI := hFd
  obtain ⟨hMd, hMr⟩ := finrank_frobeniusFieldRange_eq_of_finiteDimensional p (K := F) (M := Mi) n hFr
  haveI := hMd
  obtain ⟨t', ht'⟩ := hasPDegree_of_finrank_eq_pow p n hMr
  let eM : Mi ≃+* M :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨fun i => eM (t' i), isPBasis_map_ringEquiv p eM ht'⟩

theorem subfield_exists_isPBasis_of_pow_mem (K : Type u) [Field K] [CharP K p] {n : ℕ} (t : Fin n → K) (ht : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis t)
    (M : Subfield K) (a : ℕ) (hM : ∀ g : K, g ^ p ^ a ∈ M) : ∃ t' : Fin n → M, Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis t' := by
  haveI : CharP M p := (RingHom.charP_iff_charP (algebraMap M K) p).2 inferInstance
  obtain ⟨t', ht'⟩ := exists_isPBasis_of_pow_mem p t ((isPBasis_iff_isPBasis_of_charP p t).1 ht) M a hM
  exact ⟨t', (isPBasis_iff_isPBasis_of_charP p t').2 ht'⟩

end Desingularization.LogResolution.FiberSystems.PBasisOfSubfield
