import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CotangentSpaceDerivation
open IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

section
variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] [IsLocalRing R]

theorem exists_independent_derivations_and_span_maximalIdeal [Algebra.FormallySmooth k (ResidueField R)] [IsNoetherianRing R] (E : Set R)
    (hE : E ⊆ maximalIdeal R) {d : ℕ} (w : Fin d → R)
    (hw : AlgebraicIndependent k (fun i => residue R (w i)))
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (fun i => residue R (w i)))) (ResidueField R)] :
    ∃ (t : ℕ) (D : Fin (t + d) → R → ResidueField R),
      (∀ j, IsDerivationAlong (IsScalarTower.toAlgHom k R (ResidueField R)) (D j)) ∧ (∀ j, ∀ e ∈ E, D j e = 0) ∧
      (∀ a : Fin (t + d) → ResidueField R, (∀ f, ∑ j, a j * D j f = 0) → a = 0) ∧
      ∃ y : Fin t → R, Ideal.span (E ∪ Set.range y) = maximalIdeal R := by
  classical
  obtain ⟨ψ, hadd, hmul, hconst, hψm, hsurj⟩ := exists_cotangentSpace_derivation (k := k) (R := R)
  let E' : Set (maximalIdeal R) := {x | (x : R) ∈ E}
  let V : Submodule (ResidueField R) (CotangentSpace R) :=
    Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' E')
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ V)
  set t := Module.finrank (ResidueField R) (CotangentSpace R ⧸ V)
  have hsurjQ : ∀ q : CotangentSpace R ⧸ V,
      ∃ y : maximalIdeal R, V.mkQ ((maximalIdeal R).toCotangent y) = q := by
    intro q
    obtain ⟨x, rfl⟩ := V.mkQ_surjective q
    obtain ⟨y, rfl⟩ := (maximalIdeal R).toCotangent_surjective x
    exact ⟨y, rfl⟩
  choose y hy using fun j => hsurjQ (b j)
  have hy' : ∀ j, Submodule.Quotient.mk (p := V) ((maximalIdeal R).toCotangent (y j)) = b j := hy
  let lam : Fin t → (CotangentSpace R →ₗ[ResidueField R] ResidueField R) :=
    fun j => (b.coord j).comp V.mkQ
  have hder := fun i => exists_isDerivationAlong_apply_eq_ite (fun i => residue R (w i)) hw i
  choose dd hdd hddw using hder
  let Dv : Fin t → R → ResidueField R := fun j f => lam j (ψ f)
  let Dh : Fin d → R → ResidueField R := fun i f => dd i (residue R f)
  let D : Fin (t + d) → R → ResidueField R := Fin.addCases Dv Dh
  have hρ : ∀ a : R, IsScalarTower.toAlgHom k R (ResidueField R) a = residue R a := fun a => rfl
  have hPv : ∀ j, IsDerivationAlong (IsScalarTower.toAlgHom k R (ResidueField R)) (Dv j) := fun j =>
    ⟨fun a b => by simp [Dv, hadd], fun a b => by simp [Dv, hmul, hρ, smul_eq_mul],
      fun c => by simp [Dv, hconst]⟩
  have hPh : ∀ i, IsDerivationAlong (IsScalarTower.toAlgHom k R (ResidueField R)) (Dh i) := fun i =>
    ⟨fun a b => by simp [Dh, (hdd i).add], fun a b => by simp [Dh, (hdd i).leib, hρ],
      fun c => by
        have : residue R (algebraMap k R c) = algebraMap k (ResidueField R) c := rfl
        simp only [Dh, this]; exact (hdd i).const c⟩
  have hres0 : ∀ e ∈ maximalIdeal R, residue R e = 0 := fun e he => (residue_eq_zero_iff e).mpr he
  refine ⟨t, D, fun j => ?_, fun j e he => ?_, fun a ha => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simpa [D] using hPv j
    · simpa [D] using hPh i
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simp only [D, Fin.addCases_left, Dv]
      rw [show e = ((⟨e, hE he⟩ : maximalIdeal R) : R) from rfl, hψm]
      have : (maximalIdeal R).toCotangent ⟨e, hE he⟩ ∈ V :=
        Submodule.subset_span ⟨⟨e, hE he⟩, he, rfl⟩
      have h0 : Submodule.Quotient.mk (p := V) ((maximalIdeal R).toCotangent ⟨e, hE he⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero V).mpr this
      simp [lam, h0]
    · simp only [D, Fin.addCases_right, Dh]
      rw [hres0 e (hE he)]; exact (hdd i).map_zero
  · have hsplit : ∀ f, ∑ j, a j * D j f =
        ∑ j : Fin t, a (Fin.castAdd d j) * Dv j f + ∑ i : Fin d, a (Fin.natAdd t i) * Dh i f := by
      intro f; rw [Fin.sum_univ_add]; simp [D]
    have hh : ∀ l, a (Fin.natAdd t l) = 0 := by
      intro l
      obtain ⟨f, hf, hψf⟩ := hsurj (residue R (w l))
      have := ha f
      rw [hsplit] at this
      simp only [Dv, Dh, hψf, map_zero, mul_zero, Finset.sum_const_zero, zero_add, hf, hddw] at this
      simpa [Finset.sum_ite_eq', mul_ite] using this
    have hv : ∀ l, a (Fin.castAdd d l) = 0 := by
      intro l
      have := ha (y l)
      rw [hsplit] at this
      simp only [Dv, Dh, hψm, hres0 _ (y l).2, (hdd _).map_zero, mul_zero, Finset.sum_const_zero,
        add_zero] at this
      simpa [lam, hy', Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        using this
    funext j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · exact hv j
    · exact hh i
  · refine ⟨fun j => (y j : R), ?_⟩
    let S : Set (maximalIdeal R) := E' ∪ Set.range y
    have hspan : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' S) = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      set W := Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' S)
      have hVW : V ≤ W := Submodule.span_mono (Set.image_mono Set.subset_union_left)
      set q := V.mkQ x
      have hyW : ∀ j, (maximalIdeal R).toCotangent (y j) ∈ W := fun j =>
        Submodule.subset_span ⟨y j, Set.mem_union_right _ ⟨j, rfl⟩, rfl⟩
      let sm := ∑ j, (b.repr q j) • (maximalIdeal R).toCotangent (y j)
      have hsm : sm ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hyW j)
      have hq : V.mkQ sm = q := by
        simp only [sm, map_sum, map_smul, hy]; exact b.sum_repr q
      have hdiff : x - sm ∈ V := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hq]; simp [q]
      have : x = (x - sm) + sm := by abel
      rw [this]; exact W.add_mem (hVW hdiff) hsm
    have h2 := (IsLocalRing.CotangentSpace.span_image_eq_top_iff (s := S)).mp hspan
    have h3 : Subtype.val '' S = E ∪ Set.range fun j => (y j : R) := by
      ext x; constructor
      · rintro ⟨x, hx | ⟨j, rfl⟩, rfl⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, rfl⟩
      · rintro (hx | ⟨j, rfl⟩)
        · exact ⟨⟨x, hE hx⟩, Or.inl hx, rfl⟩
        · exact ⟨y j, Or.inr ⟨j, rfl⟩, rfl⟩
    rw [← h3]
    change Submodule.span R ((maximalIdeal R).subtype '' S) = maximalIdeal R
    rw [Submodule.span_image, h2, Submodule.map_subtype_top]

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
