import Desingularization.SemistableReduction.TaylorPolydiscs.InvariantsRestriction
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem algebraicIndependent_cons_of_algebraicIndependent {S : A} (htr : ∀ P : (invariants γ)[X], aeval S P = 0 → P = 0) {m : ℕ} {x₀ : Fin m → invariants γ}
    (hx : AlgebraicIndependent κ x₀) :
    AlgebraicIndependent κ (fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) := by
  have hx' : AlgebraicIndependent κ (fun j => (x₀ j : A)) :=
    hx.map' (f := (invariants γ).val) Subtype.val_injective
  have hle : Algebra.adjoin κ (Set.range fun j => (x₀ j : A)) ≤ invariants γ :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (x₀ j).2)
  have htrans : Transcendental (Algebra.adjoin κ (Set.range fun j => (x₀ j : A))) S := by
    rintro ⟨P, hP0, hP⟩
    apply hP0
    have hinj : Function.Injective (Subalgebra.inclusion hle) := Subalgebra.inclusion_injective hle
    have hc : (algebraMap (invariants γ) A).comp (Subalgebra.inclusion hle).toRingHom =
        algebraMap (Algebra.adjoin κ (Set.range fun j => (x₀ j : A))) A := RingHom.ext fun c => rfl
    have h1 := htr (P.map (Subalgebra.inclusion hle).toRingHom) (by
      rw [aeval_def, eval₂_map, hc]; rw [aeval_def] at hP; exact hP)
    exact (Polynomial.map_eq_zero_iff (f := (Subalgebra.inclusion hle).toRingHom) hinj).1 h1
  exact ((hx'.option_iff_transcendental S).2 htrans).comp _ (finSuccEquiv m).injective

theorem adjoin_cons_eq_top_of_adjoin_eq_top (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) {m : ℕ} {x₀ : Fin m → invariants γ}
    (hgen : Algebra.adjoin κ (Set.range x₀) = ⊤) :
    Algebra.adjoin κ (Set.range fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) = ⊤ := by
  refine eq_top_iff.2 fun f _ => mem_of_invariants_subset h0 hH hq hS hSd hdvd _ ?_ ?_ f
  · intro c hc
    have : (⟨c, hc⟩ : invariants γ) ∈ Algebra.adjoin κ (Set.range x₀) := by rw [hgen]; trivial
    have h2 : c ∈ (Algebra.adjoin κ (Set.range x₀)).map (invariants γ).val := Subalgebra.mem_map.2 ⟨_, this, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j.succ, by simp⟩
  · exact Algebra.subset_adjoin ⟨0, by simp⟩

end

section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraicIndependent_adjoin_eq_top_of_surjective {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    (hs : Function.Surjective (algebraMap κ A)) :
    ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤ :=
  ⟨0, Fin.elim0, algebraicIndependent_empty_type, eq_top_iff.2 fun y _ => by
    obtain ⟨c, rfl⟩ := hs y; exact Subalgebra.algebraMap_mem _ c⟩

theorem exists_invariants_polynomial_extension (hC : ExistsCentralAdditiveGroupAction.{u} p) {κ A : Type u} [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A]
    [IsDomain A] [Algebra κ A] [Algebra.FiniteType κ A] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ F) (hd : HasDenseOrbit Γ o) (hinf : (Γ : Set (A ≃ₐ[κ] A)).Infinite) :
    ∃ (γ : A →ₐ[κ] A[X]) (S : A) (Γ' : Subgroup (A ≃ₐ[κ] A)) (F' : ℕ → Submodule κ (invariants γ)),
      Algebra.FiniteType κ (invariants γ) ∧ IsUnipotentFiltration (invariantsGroup Γ' γ) F' ∧ HasDenseOrbit (invariantsGroup Γ' γ) (o.comp (invariants γ).val) ∧
      (∀ m (x₀ : Fin m → invariants γ), AlgebraicIndependent κ x₀ →
        AlgebraicIndependent κ (fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A))) ∧
      (∀ m (x₀ : Fin m → invariants γ), Algebra.adjoin κ (Set.range x₀) = ⊤ →
        Algebra.adjoin κ (Set.range fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) = ⊤) := by
  classical
  obtain ⟨N, a, hgen, hflag⟩ := exists_generators_flag_of_isUnipotentFiltration hF
  obtain ⟨Γ', γ, hle, hfi, h0, hH, hnt, hcomm⟩ := hC κ A Γ N a hgen hflag hinf
  have hd' : HasDenseOrbit Γ' o := hasDenseOrbit_of_finiteIndex o hd hle
  have hF' : IsUnipotentFiltration Γ' F := ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun g hg => hF.2.2.2.2 g (hle hg)⟩
  have hex : ∃ d, 0 < d ∧ ∃ f, (γ f).natDegree = d := by
    obtain ⟨f, n, hn, hne⟩ := hnt
    exact ⟨_, lt_of_lt_of_le hn (le_natDegree_of_ne_zero hne), f, rfl⟩
  obtain ⟨hq, hqf⟩ := Nat.find_spec hex
  have hmin : ∀ d, 0 < d → d < Nat.find hex → ∀ f, (γ f).natDegree ≠ d :=
    fun d hd hdq f hf => Nat.find_min hex hdq ⟨hd, f, hf⟩
  have hdvd := dvd_natDegree_of_least_pos_natDegree (κ := κ) p h0 hH _ hq hqf hmin
  obtain ⟨S, hS, hSd⟩ := exists_monic_natDegree_eq h0 hH Γ' hcomm o hd' hF' _ hq hqf
  exact ⟨γ, S, Γ', _, finiteType_invariants h0 hH hq hS hSd hdvd, isUnipotentFiltration_invariants Γ' hcomm hF', hasDenseOrbit_invariants Γ' hcomm o hd',
    fun m x₀ hx => algebraicIndependent_cons_of_algebraicIndependent (fun P hP => eq_zero_of_aeval_eq_zero_of_monic hS (by omega) P hP) hx,
    fun m x₀ hg => adjoin_cons_eq_top_of_adjoin_eq_top h0 hH hq hS hSd hdvd hg⟩

theorem exists_algebraicIndependent_adjoin_eq_top_of_bound (hC : ExistsCentralAdditiveGroupAction.{u} p) (d : ℕ) :
    ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
      [Algebra.FiniteType κ A] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) (F : ℕ → Submodule κ A),
      IsUnipotentFiltration Γ F → HasDenseOrbit Γ o → (∀ m (x : Fin m → A), AlgebraicIndependent κ x → m ≤ d) →
      ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤ := by
  induction d with
  | zero =>
    intro κ A _ _ _ _ _ _ _ Γ o F hF hd hb
    by_cases hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite
    · exact exists_algebraicIndependent_adjoin_eq_top_of_surjective (algebraMap_surjective_of_finite Γ o hd hfin)
    · obtain ⟨γ, S, Γ', F', -, -, -, hext, -⟩ := exists_invariants_polynomial_extension hC Γ o hF hd hfin
      have := hb 1 _ (hext 0 Fin.elim0 algebraicIndependent_empty_type)
      omega
  | succ d ih =>
    intro κ A _ _ _ _ _ _ _ Γ o F hF hd hb
    by_cases hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite
    · exact exists_algebraicIndependent_adjoin_eq_top_of_surjective (algebraMap_surjective_of_finite Γ o hd hfin)
    · obtain ⟨γ, S, Γ', F', hft, hF0, hd0, hext, hextg⟩ := exists_invariants_polynomial_extension hC Γ o hF hd hfin
      obtain ⟨m, x₀, hx₀, hg₀⟩ := ih κ (invariants γ) (invariantsGroup Γ' γ) (o.comp (invariants γ).val) F' hF0 hd0
        (fun m x hx => by have := hb _ _ (hext m x hx); omega)
      exact ⟨m + 1, _, hext m x₀ hx₀, hextg m x₀ hg₀⟩

theorem unipotentDenseOrbitIsPolynomialRing_of_existsCentralAdditiveGroupAction (hC : ExistsCentralAdditiveGroupAction.{u} p) : UnipotentDenseOrbitIsPolynomialRing.{u} p := by
  intro κ A _ _ _ _ _ _ Γ N a o hgen hflag hd
  classical
  have : Algebra.FiniteType κ A :=
    ⟨⟨Finset.univ.image a, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hgen]⟩⟩
  exact exists_algebraicIndependent_adjoin_eq_top_of_bound hC N κ A Γ o (weightFiltration a) (isUnipotentFiltration_weightFiltration hgen hflag) hd fun m x hx => le_of_algebraicIndependent_of_adjoin_eq_top a hgen hx

end

end Desingularization.SemistableReduction.UniversalPolydiscs.UnipotentInvariants
