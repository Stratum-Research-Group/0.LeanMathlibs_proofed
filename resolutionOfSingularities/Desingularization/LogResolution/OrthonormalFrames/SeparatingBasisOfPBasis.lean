import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisReindex
universe u
namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

theorem isPBasis_apply_ne_pow {L : Type u} [Field L] (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {τ : ι → L} (hτ : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ) (i0 : ι) (u : L) (hu : τ i0 = u ^ p) : False := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  let one : Fin p := ⟨1, hp1⟩
  let I1 : ι → Fin p := Function.update (fun _ => (⟨0, hp.out.pos⟩ : Fin p)) i0 one
  let I0 : ι → Fin p := fun _ => ⟨0, hp.out.pos⟩
  have hI10 : I1 ≠ I0 := by
    intro h
    have := congrFun h i0
    simp only [I1, I0, Function.update_self, one, Fin.mk.injEq] at this
    exact one_ne_zero this
  have hpM1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I1 = τ i0 := by
    unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial
    rw [Finset.prod_eq_single i0 (fun j _ hj => by simp [I1, Function.update_of_ne hj])
      (fun h => absurd (Finset.mem_univ i0) h)]
    simp [I1, one]
  have hpM0 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p τ I0 = 1 := by
    unfold Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial; simp [I0]
  obtain ⟨a, -, huniq⟩ := hτ (τ i0)
  have h1 := huniq (fun I => if I = I1 then 1 else 0) (by
    beta_reduce
    rw [Finset.sum_eq_single I1 (fun J _ hJ => by simp [hJ, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ I1) h)]
    simp [hpM1])
  have h0 := huniq (fun I => if I = I0 then u else 0) (by
    beta_reduce
    rw [Finset.sum_eq_single I0 (fun J _ hJ => by simp [hJ, zero_pow hp.out.ne_zero])
      (fun h => absurd (Finset.mem_univ I0) h)]
    simp [hpM0, hu])
  have := congrFun (h1.trans h0.symm) I1
  simp [hI10] at this

theorem isSeparatingBasis_of_isRelativePBasis_perfectField {k L : Type u} [Field k] [PerfectField k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    [Field L] [Algebra k L] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (x : ι → L) (e : Fin n ≃ ι)
    (h : Desingularization.LogResolution.FiberSystems.IsRelativePBasis (⊥ : IntermediateField k L) x) : Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis k (x ∘ e) := by
  classical
  haveI : CharP L p := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.charP_of_algebra p k L
  obtain ⟨l, tb, htb, hpbf⟩ := h
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (Sum.elim tb x) := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isPBasis_char_of_isPBasis p hpbf
  have hl : l = 0 := by
    by_contra hl0
    let i0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
    have hmem : tb i0 ∈ (⊥ : IntermediateField k L) := by
      rw [htb]; exact IntermediateField.subset_adjoin k _ ⟨i0, rfl⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
    haveI : ExpChar k p := ExpChar.prime hp.out
    haveI : PerfectRing k p := PerfectField.toPerfectRing p
    obtain ⟨d, hd⟩ := surjective_frobenius k p c
    refine isPBasis_apply_ne_pow p hpb (Sum.inl i0) (algebraMap k L d) ?_
    rw [Sum.elim_inl, ← hc, ← hd, frobenius_def, map_pow]
  subst hl
  let σ : Fin n ≃ Fin 0 ⊕ ι := e.trans (Equiv.emptySum (Fin 0) ι).symm
  have hσ : (Sum.elim tb x) ∘ σ = x ∘ e := by
    funext m; simp [σ, Equiv.emptySum]
  have h2 := Desingularization.LogResolution.PBasisDegree.PDegree.isPBasis_comp_equiv p (Sum.elim tb x) σ hpb
  rw [hσ] at h2
  show Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis (x ∘ e)
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
  rw [Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.ringExpChar_eq_of_charP p L]
  exact h2

end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
