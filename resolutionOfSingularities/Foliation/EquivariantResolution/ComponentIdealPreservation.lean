import Foliation.EquivariantResolution.LiftLocalCriteria
import Foliation.EquivariantResolution.DerivationPreservedIdeals

universe u

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem derivationPreservesIdeal_nilradical {k : Type u} [Field k] [CharZero k] {S : Type u} [CommRing S] [Algebra k S]
    (D : Derivation k S S) : DerivationPreservesIdeal D (nilradical S) := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_nilradical.mp hx
  have hunit : ∀ m : ℕ, IsUnit ((m + 1 : ℕ) : S) := fun m => by
    have e : ((m + 1 : ℕ) : S) = algebraMap k S ((m + 1 : ℕ) : k) := (map_natCast _ _).symm
    rw [e]
    exact (IsUnit.mk0 _ (by exact_mod_cast Nat.succ_ne_zero m)).map _
  set y := D x with hy
  have step : ∀ m r : ℕ, x ^ (m + 1) * y ^ r = 0 → x ^ m * y ^ (r + 2) = 0 := by
    intro m r h
    have h1 := congrArg D h
    rw [map_zero, Derivation.leibniz, Derivation.leibniz_pow D x (m + 1)] at h1
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, ← hy] at h1
    have h2 : x ^ (m + 1) * D (y ^ r) * y = 0 := by
      rcases r with _ | s
      · simp
      · rw [Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        linear_combination (((s + 1 : ℕ) : S) * D y) * h
    have h3 : ((m + 1 : ℕ) : S) * (x ^ m * y ^ (r + 2)) = 0 := by
      linear_combination y * h1 - h2
    exact (hunit m).mul_right_eq_zero.mp h3
  have iter : ∀ j m r : ℕ, x ^ (m + j) * y ^ r = 0 → x ^ m * y ^ (r + 2 * j) = 0 := by
    intro j
    induction j with
    | zero => intro m r h; simpa using h
    | succ j ih =>
      intro m r h
      have h' := ih (m + 1) r (by rw [show m + 1 + j = m + (j + 1) by ring]; exact h)
      have := step m (r + 2 * j) h'
      rwa [show r + 2 * j + 2 = r + 2 * (j + 1) by ring] at this
  have := iter n 0 0 (by simpa using hn)
  exact mem_nilradical.mpr ⟨2 * n, by simpa using this⟩

theorem vanishingIdealOfComponentsPreserved : VanishingIdealOfComponentsPreserved.{u} := by
  intro k _ _ X p θ Z hZ U a ha
  letI := Hironaka.sectionsAlgebra k p U.1
  obtain ⟨D, hD⟩ := θ.isDerivation U
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at ha ⊢
  intro x hx
  obtain ⟨C, hC, hxC, hCZ⟩ := hZ _ hx
  have hCirr : IsIrreducible C := hC.1
  have hη : IsGenericPoint hCirr.genericPoint C := by
    have := hCirr.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents C hC).closure_eq] at this
  have hrange : Set.range U.2.fromSpec.base = (U.1 : Set X) := U.2.range_fromSpec
  have hηU : hCirr.genericPoint ∈ (U.1 : Set X) :=
    (hη.mem_open_set_iff U.1.isOpen).mpr ⟨_, hxC, by rw [← hrange]; exact ⟨x, rfl⟩⟩
  rw [← hrange] at hηU
  obtain ⟨y, hy⟩ : ∃ y : PrimeSpectrum Γ(X, U.1), U.2.fromSpec.base y = hCirr.genericPoint := hηU
  haveI := U.2.isOpenImmersion_fromSpec
  have hemb : Topology.IsInducing U.2.fromSpec.base := U.2.fromSpec.isOpenEmbedding.isInducing
  have hyx : y ≤ x := by
    rw [PrimeSpectrum.le_iff_specializes]
    apply hemb.specializes_iff.mp
    rw [hy]
    exact hη.specializes hxC
  have hmin : y.asIdeal ∈ (nilradical Γ(X, U.1)).minimalPrimes := by
    refine ⟨⟨y.2, nilradical_le_prime y.asIdeal⟩, fun q hq hqy => ?_⟩
    let z : PrimeSpectrum Γ(X, U.1) := ⟨q, hq.1⟩
    have hzy : z ≤ y := hqy
    have hzy' : z ⤳ y := (PrimeSpectrum.le_iff_specializes z y).mp hzy
    have h1 : U.2.fromSpec.base z ⤳ hCirr.genericPoint := by
      rw [← hy]; exact hzy'.map U.2.fromSpec.base.hom.continuous
    have h2 : C ⊆ closure {U.2.fromSpec.base z} := by
      rw [← hη.def]
      exact h1.closure_subset
    have h3 : closure {U.2.fromSpec.base z} ⊆ C := hC.2 isIrreducible_singleton.closure h2
    have h4 : hCirr.genericPoint ⤳ U.2.fromSpec.base z :=
      hη.specializes (h3 (subset_closure (Set.mem_singleton _)))
    rw [← hy] at h4
    have h5 : y ≤ z := (PrimeSpectrum.le_iff_specializes y z).mpr (hemb.specializes_iff.mp h4)
    exact h5
  have hmem := minimalPrimeOfRadicalPreserved k Γ(X, U.1) D (nilradical _) y.asIdeal (Ideal.radical_isRadical ⊥) hmin
    (derivationPreservesIdeal_nilradical D) a (ha y (by have h6 := hCZ hη.mem; rw [← hy] at h6; exact h6))
  rw [hD] at hmem
  exact hyx hmem

theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop :=
  Scheme.Hom.appLE_eq_app ..

theorem closedInAffineSpaceDerivationExtends : ClosedInAffineSpaceDerivationExtends.{u} := by
  intro k _ Y _ n e _ θ
  let A := affineSpaceIdx k n
  let str := affineSpaceIdxStruct k n
  let K := Spec (CommRingCat.of k)
  let E : MvPolynomial n Γ(K, ⊤) →+* Γ(A, ⊤) := MvPolynomial.eval₂Hom (str.appTop).hom (AffineSpace.coord K)
  have hE : Function.Bijective E := by
    have h := AffineSpace.isoOfIsAffine_hom_appTop (n := n) K
    have hb : Function.Bijective ((AffineSpace.isoOfIsAffine n K).hom.appTop).hom := by
      haveI : IsIso ((AffineSpace.isoOfIsAffine n K).hom.appTop) :=
        inferInstanceAs (IsIso ((AffineSpace.isoOfIsAffine n K).hom.app ⊤))
      exact ConcreteCategory.bijective_of_isIso _
    rw [h, CommRingCat.hom_comp] at hb
    have hb2 : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(K, ⊤)))).hom.hom :=
      ConcreteCategory.bijective_of_isIso _
    exact (Function.Bijective.of_comp_iff _ hb2).mp hb
  let Eq := RingEquiv.ofBijective E hE
  have hEq : ∀ f, Eq f = E f := fun _ => rfl
  have hsurj : Function.Surjective (e.appTop).hom := e.app_surjective ⊤ (isAffineOpen_top A)
  let Yt : Y.affineOpens := ⟨⊤, isAffineOpen_top Y⟩
  let At : A.affineOpens := ⟨⊤, isAffineOpen_top A⟩
  let b : n → Γ(A, ⊤) := fun i => Function.surjInv hsurj (θ.der Yt (e.appTop (AffineSpace.coord K i)))
  have hb : ∀ i, e.appTop (b i) = θ.der Yt (e.appTop (AffineSpace.coord K i)) :=
    fun i => Function.surjInv_eq hsurj _
  let Dp : Derivation Γ(K, ⊤) (MvPolynomial n Γ(K, ⊤)) (MvPolynomial n Γ(K, ⊤)) :=
    MvPolynomial.mkDerivation Γ(K, ⊤) (fun i => Eq.symm (b i))
  let DA : Γ(A, ⊤) → Γ(A, ⊤) := fun a => Eq (Dp (Eq.symm a))
  have hDAE : ∀ f, DA (E f) = E (Dp f) := by
    intro f
    show Eq (Dp (Eq.symm (Eq f))) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have hcoord : ∀ i, E (MvPolynomial.X i) = AffineSpace.coord K i := fun i => MvPolynomial.eval₂Hom_X' _ _ _
  have hDAc : ∀ i, DA (AffineSpace.coord K i) = b i := by
    intro i
    rw [← hcoord, hDAE, MvPolynomial.mkDerivation_X]
    exact RingEquiv.apply_symm_apply Eq (b i)
  have hsAM : ∀ c : k, Hironaka.sectionsAlgebraMap k str ⊤ c =
      E (MvPolynomial.C ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
    intro c
    rw [Hironaka.sectionsAlgebraMap_eq, MvPolynomial.eval₂Hom_C, CommRingCat.comp_apply, appLE_top_eq_appTop]
  have hDA : IsElementaryDerivation (Hironaka.sectionsAlgebraMap k str (⊤ : A.Opens)) DA := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun c => ?_⟩
    · show Eq (Dp (Eq.symm (x + y))) = Eq (Dp (Eq.symm x)) + Eq (Dp (Eq.symm y))
      rw [map_add, map_add, map_add]
    · show Eq (Dp (Eq.symm (x * y))) = x * Eq (Dp (Eq.symm y)) + y * Eq (Dp (Eq.symm x))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    · rw [hsAM, hDAE, MvPolynomial.derivation_C, map_zero]
  obtain ⟨θA, hθA, -⟩ := existsUniqueDerExtOfAffine k A str DA ((derivation_exists_iff_isElementaryDerivation _ _).mpr hDA)
  refine ⟨θA, isLiftOfGlobalSectionsAffine k A Y str (e ≫ str) e θA θ ?_⟩
  intro a
  have hθAt : θA.der At = DA := hθA
  rw [hθAt]
  obtain ⟨f, rfl⟩ := hE.2 a
  induction f using MvPolynomial.induction_on with
  | C r =>
    have hr : E (MvPolynomial.C r) =
        Hironaka.sectionsAlgebraMap k str ⊤ ((Scheme.ΓSpecIso (CommRingCat.of k)).hom r) := by
      rw [hsAM, commRingCatIso_inv_hom_apply]
    rw [hDAE, MvPolynomial.derivation_C, map_zero, map_zero, hr, ← appLE_top_eq_appTop e (le_refl _)]
    erw [appLE_sectionsAlgebraMap k str e]
    exact (θ.isElementaryDerivation_der Yt).2.2 _
  | add f g hf hg =>
    rw [map_add, map_add, (θ.isElementaryDerivation_der Yt).1, hf, hg, (show DA (E f + E g) = DA (E f) + DA (E g) from hDA.1 _ _),
      map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, (θ.isElementaryDerivation_der Yt).2.1, hf, hcoord, ← hb, hDA.2.1, map_add, map_mul, map_mul, hDAc]

end Foliation.EquivariantResolution
