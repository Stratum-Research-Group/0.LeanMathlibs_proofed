import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IndependentDerivations
noncomputable section
open MvPolynomial IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

abbrev SpecialFiber (O Z : Type u) [CommRing O] [CommRing Z] [Algebra O Z] (𝔪 : Ideal O) : Type u := Z ⧸ 𝔪.map (algebraMap O Z)

theorem exists_residue_coords_derivations_of_essFiniteType {O Z : Type u} [CommRing O] [CommRing Z] [Algebra O Z] [IsLocalRing Z] [Algebra.EssFiniteType O Z]
    (𝔪 : Ideal O) [h𝔪 : 𝔪.IsMaximal] (hperf : @PerfectField (O ⧸ 𝔪) (Ideal.Quotient.field 𝔪))
    (h𝔪Z : ∀ a ∈ 𝔪, algebraMap O Z a ∈ maximalIdeal Z)
    (E : Set Z) (hE : E ⊆ maximalIdeal Z) (h𝔪E : ∀ a ∈ 𝔪, algebraMap O Z a ∈ Ideal.span E) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra O κ) (r : Z →ₐ[O] κ),
      (∀ x, r x = 0 ↔ x ∈ maximalIdeal Z) ∧ Function.Surjective r ∧
      ∃ (d : ℕ) (w : Fin d → Z),
        (∀ p : MvPolynomial (Fin d) O, (∃ n, p.coeff n ∉ 𝔪) → r (aeval w p) ≠ 0) ∧
        (∀ f : Z, ∃ q : MvPolynomial (Option (Fin d)) O, (∃ n, q.coeff n ∉ 𝔪) ∧
          r (aeval (fun o => Option.elim o f w) q) = 0 ∧ r (aeval (fun o => Option.elim o f w) (pderiv none q)) ≠ 0) ∧
        ∃ (t : ℕ) (D : Fin (t + d) → Z → κ), (∀ j, IsDerivationAlong r (D j)) ∧ (∀ j, ∀ e ∈ E, D j e = 0) ∧
          (∀ a : Fin (t + d) → κ, (∀ f, ∑ j, a j * D j f = 0) → a = 0) ∧
          ∃ y : Fin t → Z, Ideal.span (E ∪ Set.range y) = maximalIdeal Z := by
  classical
  letI : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  haveI : PerfectField (O ⧸ 𝔪) := hperf
  have hIle : 𝔪.map (algebraMap O Z) ≤ maximalIdeal Z := Ideal.map_le_iff_le_comap.2 fun a ha => h𝔪Z a ha
  have hIne : 𝔪.map (algebraMap O Z) ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal Z).ne_top (top_le_iff.1 (h ▸ hIle))
  haveI : Nontrivial (SpecialFiber O Z 𝔪) := Ideal.Quotient.nontrivial_iff.2 hIne
  haveI : IsLocalRing (SpecialFiber O Z 𝔪) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI : IsScalarTower O (O ⧸ 𝔪) (SpecialFiber O Z 𝔪) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType Z (SpecialFiber O Z 𝔪) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId Z _) Ideal.Quotient.mk_surjective
  haveI : Algebra.EssFiniteType Z (SpecialFiber O Z 𝔪) := Algebra.EssFiniteType.of_finiteType _ _
  haveI : Algebra.EssFiniteType O (SpecialFiber O Z 𝔪) := Algebra.EssFiniteType.comp O Z _
  haveI : Algebra.EssFiniteType (O ⧸ 𝔪) (SpecialFiber O Z 𝔪) := Algebra.EssFiniteType.of_comp O _ _
  haveI : IsNoetherianRing (SpecialFiber O Z 𝔪) := Algebra.EssFiniteType.isNoetherianRing (O ⧸ 𝔪) _
  haveI : Algebra.FiniteType (SpecialFiber O Z 𝔪) (ResidueField (SpecialFiber O Z 𝔪)) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId (SpecialFiber O Z 𝔪) _) residue_surjective
  haveI : Algebra.EssFiniteType (SpecialFiber O Z 𝔪) (ResidueField (SpecialFiber O Z 𝔪)) := Algebra.EssFiniteType.of_finiteType _ _
  haveI : Algebra.EssFiniteType (O ⧸ 𝔪) (ResidueField (SpecialFiber O Z 𝔪)) := Algebra.EssFiniteType.comp (O ⧸ 𝔪) (SpecialFiber O Z 𝔪) _
  haveI : IsScalarTower O (O ⧸ 𝔪) (ResidueField (SpecialFiber O Z 𝔪)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField (O ⧸ 𝔪) (ResidueField (SpecialFiber O Z 𝔪))
  let w0 : Fin s.card → ResidueField (SpecialFiber O Z 𝔪) := fun i => (s.equivFin.symm i : ResidueField (SpecialFiber O Z 𝔪))
  have hrange : Set.range w0 = (s : Set (ResidueField (SpecialFiber O Z 𝔪))) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp [w0]⟩
  have hw : IsTranscendenceBasis (O ⧸ 𝔪) w0 := IsTranscendenceBasis.comp_equiv s.equivFin.symm hs
  have hsep' : ∀ a : ResidueField (SpecialFiber O Z 𝔪), IsSeparable (IntermediateField.adjoin (O ⧸ 𝔪) (Set.range w0)) a := by
    rw [hrange]; exact fun a => Algebra.IsSeparable.isSeparable _ a
  let L : ResidueField (SpecialFiber O Z 𝔪) → SpecialFiber O Z 𝔪 := Function.surjInv residue_surjective
  have hL : ∀ x, residue (SpecialFiber O Z 𝔪) (L x) = x := fun x => Function.surjInv_eq residue_surjective x
  let Lz : SpecialFiber O Z 𝔪 → Z := Function.surjInv Ideal.Quotient.mk_surjective
  have hLz : ∀ x, Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) (Lz x) = x := fun x =>
    Function.surjInv_eq Ideal.Quotient.mk_surjective x
  let r : Z →ₐ[O] ResidueField (SpecialFiber O Z 𝔪) :=
    (IsScalarTower.toAlgHom O (SpecialFiber O Z 𝔪) (ResidueField (SpecialFiber O Z 𝔪))).comp (IsScalarTower.toAlgHom O Z (SpecialFiber O Z 𝔪))
  have hr : ∀ x, r x = residue (SpecialFiber O Z 𝔪) (Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) x) := fun _ => rfl
  have hker : ∀ x, r x = 0 ↔ x ∈ maximalIdeal Z := by
    intro x
    rw [hr, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
    refine ⟨fun h => ?_, fun h => h.map _⟩
    by_contra hx
    obtain ⟨y', hy'⟩ := h.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have h1 : x * y - 1 ∈ 𝔪.map (algebraMap O Z) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, _root_.map_mul, hy', _root_.map_one, sub_self]
    have h2 : x * y ∈ maximalIdeal Z := Ideal.mul_mem_right _ _ ((mem_maximalIdeal x).2 hx)
    have h3 : (1 : Z) ∈ maximalIdeal Z := by
      have := Ideal.sub_mem _ h2 (hIle h1)
      rwa [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal Z).ne_top ((Ideal.eq_top_iff_one _).2 h3)
  let wb : Fin s.card → SpecialFiber O Z 𝔪 := fun i => L (w0 i)
  let w : Fin s.card → Z := fun i => Lz (wb i)
  have hwL : (fun i => residue (SpecialFiber O Z 𝔪) (wb i)) = w0 := funext fun i => hL (w0 i)
  have hrw : (fun i => r (w i)) = w0 := funext fun i => by rw [hr, hLz]; exact hL (w0 i)
  have hrae : ∀ {ι : Type} (v : ι → Z) (q : MvPolynomial ι O), r (aeval v q) = aeval (fun i => r (v i)) q :=
    fun v q => comp_aeval_apply v r q
  have e1 : ∀ {ι : Type} (x : ι → ResidueField (SpecialFiber O Z 𝔪)) (T : MvPolynomial ι O),
      aeval x (map (algebraMap O (O ⧸ 𝔪)) T) = aeval x T := fun x T => by rw [aeval_map_algebraMap]
  have hcoef : ∀ {ι : Type} (T : MvPolynomial ι O), map (algebraMap O (O ⧸ 𝔪)) T ≠ 0 → ∃ n, T.coeff n ∉ 𝔪 := by
    intro ι T hT
    by_contra hcon
    apply hT
    ext n
    rw [coeff_map, MvPolynomial.coeff_zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (by by_contra h; exact hcon ⟨n, h⟩)
  let Eb : Set (SpecialFiber O Z 𝔪) := Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) '' E
  have hmemb : ∀ x : Z, Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) x ∈ maximalIdeal (SpecialFiber O Z 𝔪) ↔ x ∈ maximalIdeal Z :=
    fun x => by rw [← hker, hr, residue_eq_zero_iff]
  have hEb : Eb ⊆ maximalIdeal (SpecialFiber O Z 𝔪) := by
    rintro _ ⟨e, he, rfl⟩; exact (hmemb e).2 (hE he)
  have hwi : AlgebraicIndependent (O ⧸ 𝔪) (fun i => residue (SpecialFiber O Z 𝔪) (wb i)) := by rw [hwL]; exact hw.1
  haveI : Algebra.IsSeparable (IntermediateField.adjoin (O ⧸ 𝔪) (Set.range fun i => residue (SpecialFiber O Z 𝔪) (wb i)))
      (ResidueField (SpecialFiber O Z 𝔪)) := by rw [hwL, hrange]; exact hsep
  have hzs := exists_independent_derivations_and_span_maximalIdeal (k := O ⧸ 𝔪) Eb hEb wb hwi
  obtain ⟨t, Db, hP, hkill, hind, yb, hyb⟩ := hzs
  have hsurj : Function.Surjective r := fun x => by
    obtain ⟨y, rfl⟩ := residue_surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, rfl⟩
  refine ⟨ResidueField (SpecialFiber O Z 𝔪), inferInstance, inferInstance, r, hker, hsurj, s.card, w, ?_, ?_, t,
    fun j f => Db j (Ideal.Quotient.mk _ f), ?_, ?_, ?_, fun i => Lz (yb i), ?_⟩
  · rintro p ⟨n, hn⟩ h0
    rw [hrae, hrw, ← e1] at h0
    have h1 := congrArg (coeff n) ((algebraicIndependent_iff.1 hw.1) _ h0)
    rw [coeff_map, MvPolynomial.coeff_zero_apply] at h1
    exact hn (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  · intro f
    obtain ⟨qb, hq0, hq1⟩ := exists_mvPolynomial_root_pderiv_ne_zero_of_isSeparable w0 (r f) (hsep' _)
    obtain ⟨q, rfl⟩ := map_surjective (algebraMap O (O ⧸ 𝔪)) Ideal.Quotient.mk_surjective qb
    have hv : (fun o : Option (Fin s.card) => r (Option.elim o f w)) = fun o => Option.elim o (r f) w0 := by
      funext o
      cases o with
      | none => rfl
      | some i => exact congrFun hrw i
    refine ⟨q, hcoef q (fun h0 => hq1 (by rw [h0, _root_.map_zero, _root_.map_zero])), ?_, ?_⟩
    · rw [hrae, hv, ← e1]; exact hq0
    · rw [hrae, hv, ← e1, ← pderiv_map]; exact hq1
  · intro j
    refine ⟨fun a b => ?_, fun a b => ?_, fun c => ?_⟩
    · show Db j (Ideal.Quotient.mk _ (a + b)) = _
      rw [_root_.map_add, (hP j).add]
    · show Db j (Ideal.Quotient.mk _ (a * b)) = _
      rw [_root_.map_mul, (hP j).leib]; rfl
    · exact (hP j).const (Ideal.Quotient.mk 𝔪 c)
  · intro j e he
    exact hkill j _ ⟨e, he, rfl⟩
  · intro a ha
    refine hind a fun f => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact ha f
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (hx | ⟨i, rfl⟩)
      · exact hE hx
      · refine (hmemb _).1 ?_
        rw [hLz, ← hyb]; exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    · intro x hx
      have h1 : Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) x ∈
          Ideal.map (Ideal.Quotient.mk (𝔪.map (algebraMap O Z))) (Ideal.span (E ∪ Set.range fun i => Lz (yb i))) := by
        rw [Ideal.map_span, Set.image_union, ← Set.range_comp]
        have h2 : (Ideal.Quotient.mk (𝔪.map (algebraMap O Z)) ∘ fun i => Lz (yb i)) = yb := funext fun i => hLz (yb i)
        rw [h2, hyb]
        exact (hmemb x).2 hx
      obtain ⟨x', hx', hxx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
      have h3 : x - x' ∈ 𝔪.map (algebraMap O Z) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, _root_.map_sub, hxx, sub_self]
      have h4 : 𝔪.map (algebraMap O Z) ≤ Ideal.span (E ∪ Set.range fun i => Lz (yb i)) :=
        Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.span_mono Set.subset_union_left (h𝔪E a ha)
      have h5 := Ideal.add_mem _ (h4 h3) hx'
      rwa [sub_add_cancel] at h5

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
