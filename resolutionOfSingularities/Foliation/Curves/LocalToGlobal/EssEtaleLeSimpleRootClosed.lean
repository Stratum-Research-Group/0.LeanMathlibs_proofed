import Foliation.Curves.LocalToGlobal.HenselizationAlongValuationUniversal

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E] {V : ValuationSubring E}

theorem le_of_essentiallyEtale_of_simpleRootClosed {A B N : Subalgebra k E} (hAB : A ≤ B) (hAN : A ≤ N)
    (hess : @Algebra.EssentiallyEtale A B _ _ (Subalgebra.inclusion hAB).toRingHom.toAlgebra)
    (hBunit : ∀ b : B, IsUnit b → V.valuation (b : E) = 1)
    (hNroot : ∀ F : E[X], F.Monic → (∀ i, F.coeff i ∈ N) → ∀ y ∈ B, F.IsRoot y →
      V.valuation (F.derivative.eval y) = 1 → y ∈ N)
    (hNinv : ∀ x ∈ N, V.valuation x = 1 → x⁻¹ ∈ N) : B ≤ N := by
  classical
  letI algAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  obtain ⟨E', _, _, hEt, q, hq, ⟨iso⟩⟩ := hess
  haveI := hEt
  obtain ⟨f, hfq, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) q
  let L := Localization.Away f
  let P : StandardEtalePresentation A L := hstd.nonempty_standardEtalePresentation.some
  have hfu : IsUnit (algebraMap E' (Localization.AtPrime q) f) :=
    IsLocalization.map_units (Localization.AtPrime q) (⟨f, hfq⟩ : q.primeCompl)
  let lift : L →+* Localization.AtPrime q := IsLocalization.Away.lift f hfu
  have hlift : ∀ e : E', lift (algebraMap E' L e) = algebraMap E' (Localization.AtPrime q) e :=
    fun e => IsLocalization.Away.lift_eq f hfu e

  let toB : L →+* B := (iso : Localization.AtPrime q →+* B).comp lift
  let θ : E' →+* E := B.val.toRingHom.comp ((iso : Localization.AtPrime q →+* B).comp
    (algebraMap E' (Localization.AtPrime q)))
  let lam : L →+* E := B.val.toRingHom.comp toB
  have hlamθ : ∀ e : E', lam (algebraMap E' L e) = θ e := fun e => by
    show ((iso (lift (algebraMap E' L e)) : B) : E) = ((iso (algebraMap E' (Localization.AtPrime q) e) : B) : E)
    rw [hlift]
  have hlamA : ∀ a : A, lam (algebraMap A L a) = (a : E) := by
    intro a
    show ((iso (lift (algebraMap A L a)) : B) : E) = (a : E)
    rw [IsScalarTower.algebraMap_apply A E' L, hlift, ← IsScalarTower.algebraMap_apply A E' (Localization.AtPrime q),
      AlgEquiv.commutes]
    rfl
  have hlamaeval : ∀ (p : A[X]) (z : L), lam (aeval z p) = aeval (lam z) p := by
    intro p z
    rw [aeval_def, Polynomial.hom_eval₂, aeval_def]
    congr 1
    exact RingHom.ext hlamA
  have hunitB : ∀ z : L, IsUnit z → V.valuation (lam z) = 1 := fun z hz => hBunit _ (hz.map toB)
  have hmemB : ∀ z : L, lam z ∈ B := fun z => (toB z).2

  set y := lam P.x with hy
  have hpm : P.f.Monic := P.monic_f
  have hpy : aeval y P.f = 0 := by rw [hy, ← hlamaeval, P.hasMap.1, _root_.map_zero]
  have hpd : V.valuation (aeval y (derivative P.f)) = 1 := by
    rw [hy, ← hlamaeval]; exact hunitB _ P.hasMap.isUnit_derivative_f
  have hyN : y ∈ N := by
    refine hNroot (P.f.map (algebraMap A E)) (hpm.map _) (fun i => ?_) y (hmemB _) ?_ ?_
    · rw [coeff_map]; exact hAN (P.f.coeff i).2
    · rw [IsRoot, eval_map_algebraMap]; exact hpy
    · rw [derivative_map, eval_map_algebraMap]; exact hpd
  have haevN : ∀ p : A[X], aeval y p ∈ N := Foliation.Curves.LocalToGlobal.aeval_mem_subalgebra_of_subset N (fun s hs => hAN hs) hyN

  have hθN : ∀ e : E', θ e ∈ N := by
    intro e
    obtain ⟨p, n, hpn⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap E' L e)
    have e1 := congrArg lam hpn
    rw [_root_.map_mul, _root_.map_pow, hlamθ, hlamaeval, hlamaeval] at e1
    have hg1 : V.valuation (aeval y P.g) = 1 := by rw [hy, ← hlamaeval]; exact hunitB _ P.hasMap.2
    have hgN : (aeval y P.g)⁻¹ ∈ N := hNinv _ (haevN _) hg1
    have hg0 : aeval y P.g ≠ 0 := Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hg1
    have e2 : θ e = aeval y p * ((aeval y P.g)⁻¹) ^ n := by
      rw [← e1, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hg0), mul_one]
    rw [e2]
    exact mul_mem (haevN p) (pow_mem hgN n)

  intro b hb
  obtain ⟨z, hz⟩ := iso.surjective ⟨b, hb⟩
  obtain ⟨⟨e, s⟩, hes⟩ := IsLocalization.mk'_surjective q.primeCompl z
  have hsu : IsUnit (algebraMap E' (Localization.AtPrime q) (s : E')) := IsLocalization.map_units _ s
  have hθs : V.valuation (θ s) = 1 := hBunit _ (hsu.map (iso : Localization.AtPrime q →+* B))
  have e3 : b * θ s = θ e := by
    have := congrArg (fun w => ((iso w : B) : E)) (IsLocalization.mk'_spec (Localization.AtPrime q) e s)
    have hes' : IsLocalization.mk' (Localization.AtPrime q) e s = z := hes
    simp only [_root_.map_mul] at this
    rw [hes', hz] at this
    exact this
  have e4 : b = θ e * (θ s)⁻¹ := by rw [← e3, mul_assoc, mul_inv_cancel₀ (Foliation.Curves.LocalToGlobal.ne_zero_of_valuation_eq_one V hθs), mul_one]
  rw [e4]
  exact mul_mem (hθN e) (hNinv _ (hθN s) hθs)

end Foliation.Curves.LocalToGlobal
