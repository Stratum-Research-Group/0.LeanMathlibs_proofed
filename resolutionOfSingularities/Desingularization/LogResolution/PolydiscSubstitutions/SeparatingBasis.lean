import Desingularization.LogResolution.PolydiscSubstitutions.LeafFiberSystem
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {n j : ℕ}

lemma isRelativePBasis_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (ht : IsSeparatingBasis k t) :
    IsRelativePBasis (DeckTransformations.baseSubfield k t j) (fun l : Fin (n - j) => t ⟨j + l, by omega⟩) := by
  let g : Fin j ⊕ Fin (n - j) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have ht' : IsPBasis t := ht
  refine ⟨j, fun m : Fin j => t (Fin.castLE (by omega) m), ?_, ?_⟩
  · unfold DeckTransformations.baseSubfield; congr 1
    ext x; constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, hm⟩, congrArg t (Fin.ext rfl)⟩
    · rintro ⟨m, rfl⟩; exact ⟨Fin.castLE (by omega) m, by simp, rfl⟩
  · have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv g ht'
    convert this using 1
    funext x; rcases x with m | l
    · show t _ = t _; congr 1
    · show t _ = t _; congr 1

lemma isRelativePBasis_separatingBasis [PerfectField k] (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K)
    (hb : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1), t m.1 ∈ M) (yv : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) → M) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m))
    (h : IsRelativePBasis (⊥ : IntermediateField k M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) => (⟨t m.1, hb m⟩ : M)) yv)) :
    IsRelativePBasis (adjoin k (Set.range fun m : Fin j => tb m.castSucc)) (separatingBasis hj (tb (Fin.last j)) yv) := by
  classical
  have hpb := Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv.isPBasis_of_isRelativePBasis_bot h
  let g : Fin j ⊕ Fin (n - j) → Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) :=
    Sum.elim (fun m => Sum.inl ⟨Fin.castLE hj m.castSucc, by simp⟩)
      (fun l => if hl : (l : ℕ) = 0 then Sum.inl ⟨Fin.castLE hj (Fin.last j), by simp⟩
        else Sum.inr ⟨⟨j + l, by omega⟩, by simp; omega⟩)
  have hinj : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hab
    · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
      congr 1; apply Fin.ext; have := congrArg Fin.val hab; simpa using this
    · split_ifs at hab with hb0
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
    · split_ifs at hab with ha0
      · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hab
        exfalso; have := congrArg Fin.val hab; simp at this; omega
    · split_ifs at hab with ha0 hb0 hb0
      · congr 1; apply Fin.ext; omega
      · simp only [Sum.inr.injEq, Subtype.mk.injEq] at hab
        congr 1; apply Fin.ext; have := congrArg Fin.val hab; simp at this; omega
  have hsurj : Function.Surjective g := by
    rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · simp at hm
      by_cases hmj : (m : ℕ) < j
      · refine ⟨Sum.inl ⟨m, hmj⟩, ?_⟩
        simp only [g, Sum.elim_inl, Sum.inl.injEq, Subtype.mk.injEq]; apply Fin.ext; simp
      · refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
        simp only [g, Sum.elim_inr]
        split_ifs with h0
        · simp only [Sum.inl.injEq, Subtype.mk.injEq]; apply Fin.ext; simp; omega
        · exact absurd trivial h0
    · simp at hm
      refine ⟨Sum.inr ⟨m - j, by omega⟩, ?_⟩
      simp only [g, Sum.elim_inr]
      split_ifs with h0
      · exfalso; omega
      · simp only [Sum.inr.injEq, Subtype.mk.injEq]; apply Fin.ext; simp; omega
  have e : Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n (j + 1) => (⟨t m.1, hb m⟩ : M)) yv ∘ g =
      Sum.elim (fun m : Fin j => tb m.castSucc) (separatingBasis hj (tb (Fin.last j)) yv) := by
    funext x
    rcases x with m | l
    · simp only [g, Function.comp, Sum.elim_inl]; apply Subtype.ext; rw [htb]
    · simp only [g, Function.comp, Sum.elim_inr, separatingBasis]
      split_ifs with hl
      · simp only [Sum.elim_inl]; apply Subtype.ext; rw [htb]
      · rfl
  refine ⟨j, fun m => tb m.castSucc, rfl, ?_⟩
  have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (Equiv.ofBijective g ⟨hinj, hsurj⟩) hpb
  rw [← e]; exact this

lemma map_adjoin_eq_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m)) :
    (adjoin k (Set.range fun m : Fin j => tb m.castSucc)).map M.val = DeckTransformations.baseSubfield k t j := by
  rw [adjoin_map]; unfold DeckTransformations.baseSubfield; congr 1
  ext x; constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨Fin.castLE hj m.castSucc, by simp, ?_⟩
    simp [htb]
  · rintro ⟨m, hm, rfl⟩
    refine ⟨tb (Fin.castSucc ⟨m.1, hm⟩), ⟨⟨m.1, hm⟩, rfl⟩, ?_⟩
    show ((tb _ : M) : K) = _
    rw [htb]; rfl

lemma comap_baseSubfield (hj : j + 1 ≤ n) (t : Fin n → K) (M : IntermediateField k K) (tb : Fin (j + 1) → M)
    (htb : ∀ m, (tb m : K) = t (Fin.castLE hj m)) :
    (DeckTransformations.baseSubfield k t j).comap M.val = adjoin k (Set.range fun m : Fin j => tb m.castSucc) := by
  rw [← map_adjoin_eq_baseSubfield hj t M tb htb, comap_map]

end

lemma constantCoeff_jacobian {P : Type u} [NormedField P] {d : ℕ} (β : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries d P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  show ((((0 : Fin d →₀ ℕ) b + 1 : ℕ)) : P) * coeff (0 + Finsupp.single b 1) (β a) = _
  simp

end Desingularization.LogResolution.ArtinSchreierFlows.FiberAlgHom
