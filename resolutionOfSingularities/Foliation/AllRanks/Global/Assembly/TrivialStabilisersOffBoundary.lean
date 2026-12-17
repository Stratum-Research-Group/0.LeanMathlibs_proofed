import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements

set_option linter.style.haveILetI false

open Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem eq_of_comp_eq_of_etale_away {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (φ : R →+* S) (g : R)
    (het : (Localization.awayMap φ g).Etale) (I : Ideal T) (hI : ⨅ i, I ^ i = ⊥) (u v : S →+* T)
    (huv : u.comp φ = v.comp φ) (hg : IsUnit (u (φ g))) (hmod : ∀ s, u s - v s ∈ I) : u = v := by
  have hgv : IsUnit (v (φ g)) := by
    have : v (φ g) = u (φ g) := (RingHom.congr_fun huv g).symm
    rw [this]; exact hg
  let u' : Localization.Away (φ g) →+* T := IsLocalization.Away.lift (φ g) hg
  let v' : Localization.Away (φ g) →+* T := IsLocalization.Away.lift (φ g) hgv
  have hu' : ∀ s, u' (algebraMap S _ s) = u s := fun s => IsLocalization.Away.lift_eq (φ g) hg s
  have hv' : ∀ s, v' (algebraMap S _ s) = v s := fun s => IsLocalization.Away.lift_eq (φ g) hgv s
  letI : Algebra (Localization.Away g) (Localization.Away (φ g)) := (Localization.awayMap φ g).toAlgebra
  haveI : Algebra.Etale (Localization.Away g) (Localization.Away (φ g)) := het
  letI : Algebra (Localization.Away g) T := (u'.comp (Localization.awayMap φ g)).toAlgebra
  have hcomp : v'.comp (Localization.awayMap φ g) = u'.comp (Localization.awayMap φ g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext r
    simp only [RingHom.comp_apply]
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, hu', hv']
    exact (RingHom.congr_fun huv r).symm
  let U : Localization.Away (φ g) →ₐ[Localization.Away g] T := { u' with commutes' := fun r => rfl }
  let V : Localization.Away (φ g) →ₐ[Localization.Away g] T :=
    { v' with commutes' := fun r => RingHom.congr_fun hcomp r }
  have hUV : U = V := by
    apply Algebra.FormallyUnramified.ext_of_iInf I hI
    intro x
    have h2 : (Ideal.Quotient.mk I).comp u' = (Ideal.Quotient.mk I).comp v' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (φ g))
      ext s
      simp only [RingHom.comp_apply]
      rw [hu', hv']
      exact Ideal.Quotient.eq.2 (hmod s)
    exact RingHom.congr_fun h2 x
  ext s
  rw [← hu', ← hv']
  exact congrArg (fun W : Localization.Away (φ g) →ₐ[Localization.Away g] T => W (algebraMap S _ s)) hUV

theorem aut_fixes_chart_of_maps_maximal (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (sX s1 : ℕ) (AX : Fin sX → Subalgebra k K)
    (π : IdealSheaf k K) (A1 : Fin s1 → Subalgebra k K) (A : Subalgebra k K) (f : K) (L : IntermediateField k E)
    (hTC : IsGoodKummerChart K F AX π A1 A f L)
    (hfrac : ∀ z ∈ L, ∃ a ∈ integralClosureInField K A L, ∃ b ∈ integralClosureInField K A L, b ≠ 0 ∧ z = a / b)
    (Bq : Subalgebra k E) (hDB : integralClosureInField K A L ≤ Bq) (hBL : Bq ≤ L.toSubalgebra) (hBfg : Bq.FG)
    (hB : IsAutomorphismStable K Bq) (p : Ideal Bq) (hp : p.IsMaximal) (hfp : ¬ ∃ a ∈ p, (a : E) = ((f : K) : E))
    (σ : E ≃ₐ[K] E) (hσ : ∀ b : Bq, b ∈ p → (⟨σ b, hB σ b b.2⟩ : Bq) ∈ p) :
    ∀ b ∈ Bq, σ b = b := by
  obtain ⟨-, -, -, -, -, hKL, -, -, -, -, -, het, -⟩ := hTC
  have hσA : ∀ a ∈ Statement.mapToExtension K A, σ a = a := by
    rintro _ ⟨a, -, rfl⟩
    exact σ.commutes a
  have hAD : Statement.mapToExtension K A ≤ integralClosureInField K A L := by
    intro a ha
    refine ⟨(integralClosure (Statement.mapToExtension K A) E).algebraMap_mem ⟨a, ha⟩, ?_⟩
    obtain ⟨a', -, rfl⟩ := ha
    exact hKL a'.2
  haveI : Algebra.FiniteType k Bq := (Subalgebra.fg_iff_finiteType Bq).1 hBfg
  haveI : IsNoetherianRing Bq := Algebra.FiniteType.isNoetherianRing k Bq

  have hres : ∀ b : Bq, ∃ c : k, b - algebraMap k Bq c ∈ p := by
    intro b
    letI : Field (Bq ⧸ p) := Ideal.Quotient.field p
    have : Module.Finite k (Bq ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (Bq ⧸ p)
    have hsurj : Function.Surjective (algebraMap k (Bq ⧸ p)) :=
      (@IsAlgClosed.algebraMap_bijective_of_isIntegral k (Bq ⧸ p) _ _ _ _ _
        (Algebra.IsIntegral.of_finite (R := k) (B := Bq ⧸ p))).2
    obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk p b)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq]
    exact hc.symm

  let sB : Bq →+* Bq :=
    { toFun := fun b => ⟨σ b, hB σ b b.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : E) (b : E))
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ (a : E) (b : E)) }
  have hsB : ∀ b : Bq, ((sB b : Bq) : E) = σ b := fun _ => rfl
  have hsBp : ∀ b : Bq, b - sB b ∈ p := by
    intro b
    obtain ⟨c, hc⟩ := hres b
    have h1 : sB (b - algebraMap k Bq c) ∈ p := hσ _ hc
    have h2 : sB (algebraMap k Bq c) = algebraMap k Bq c := by
      apply Subtype.ext
      rw [hsB]
      change σ (algebraMap k E c) = algebraMap k E c
      rw [IsScalarTower.algebraMap_apply k K E]
      exact σ.commutes _
    have h3 : b - sB b = (b - algebraMap k Bq c) - sB (b - algebraMap k Bq c) := by
      rw [map_sub, h2]; ring
    rw [h3]
    exact p.sub_mem hc h1

  let iAB : Statement.mapToExtension K A →+* Bq := (Subalgebra.inclusion (hAD.trans hDB)).toRingHom
  haveI hpp : p.IsPrime := hp.isPrime
  obtain ⟨g, hgP, hle, hetg⟩ := het (p.comap iAB) (Ideal.comap_isPrime iAB p) (by
    intro a ha hap
    exact hfp ⟨iAB a, hap, ha⟩)
  let T := Localization.AtPrime p
  let iDB : integralClosureInField K A L →+* Bq := (Subalgebra.inclusion hDB).toRingHom
  let uu : integralClosureInField K A L →+* T := (algebraMap Bq T).comp iDB
  let vv : integralClosureInField K A L →+* T := (algebraMap Bq T).comp (sB.comp iDB)
  have huv : uu = vv := by
    apply eq_of_comp_eq_of_etale_away (Subalgebra.inclusion hle).toRingHom g hetg (IsLocalRing.maximalIdeal T)
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal T).ne_top) uu vv
    · ext a
      change algebraMap Bq T _ = algebraMap Bq T _
      congr 1
      apply Subtype.ext
      exact (hσA a a.2).symm
    · exact IsLocalization.map_units T (⟨iAB g, hgP⟩ : p.primeCompl)
    · intro s
      change algebraMap Bq T (iDB s) - algebraMap Bq T (sB (iDB s)) ∈ _
      rw [← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff T p]
      exact hsBp _
  have hinj : Function.Injective (algebraMap Bq T) :=
    IsLocalization.injective T p.primeCompl_le_nonZeroDivisors
  have hσD : ∀ d ∈ integralClosureInField K A L, σ d = d := by
    intro d hd
    have h1 : algebraMap Bq T (iDB ⟨d, hd⟩) = algebraMap Bq T (sB (iDB ⟨d, hd⟩)) :=
      RingHom.congr_fun huv ⟨d, hd⟩
    exact (congrArg Subtype.val (hinj h1)).symm
  intro b hb
  obtain ⟨a, ha, c, hc, -, rfl⟩ := hfrac b (hBL hb)
  rw [map_div₀, hσD a ha, hσD c hc]

end Foliation.AllRanks.Global.Assembly
