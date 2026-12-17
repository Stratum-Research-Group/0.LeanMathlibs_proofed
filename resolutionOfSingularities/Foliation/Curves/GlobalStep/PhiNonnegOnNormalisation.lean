import Mathlib
import Foliation.Curves.GlobalStep.LocalAlgebraStatements
import Foliation.Algebra.Seidenberg

namespace Foliation.Curves.GlobalStep
open Statement.ProjectiveCoordinates
universe u

section LogDer
variable {k L : Type*} [Field k] [Field L] [Algebra k L] (θ : Derivation k L L)

theorem derivation_logDer_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    θ (x * y) * (x * y)⁻¹ = θ x * x⁻¹ + θ y * y⁻¹ := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_logDer_pow {x : L} (hx : x ≠ 0) (n : ℕ) :
    θ (x ^ n) * (x ^ n)⁻¹ = (n : L) * (θ x * x⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_logDer_mul θ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem derivation_logDer_div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    θ (x / y) * (x / y)⁻¹ = θ x * x⁻¹ - θ y * y⁻¹ := by
  have h := derivation_logDer_mul θ (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h]; ring

end LogDer

theorem derivationOrderNonnegAtHeightOnePrimes : DerivationOrderNonnegAtHeightOnePrimes.{u} := by
  intro k L _ _ _ _ Bq hBfg hfrac fπ hfB hf0 θ hθB hθf A' hA' P hP _hht hfP μ hμ f hf

  have : Algebra.FiniteType k Bq := (Subalgebra.fg_iff_finiteType Bq).mp hBfg
  have : IsNoetherianRing Bq := Algebra.FiniteType.isNoetherianRing k Bq
  let : Algebra ℚ Bq := ((algebraMap k Bq).comp (algebraMap ℚ k)).toAlgebra
  have : FaithfulSMul Bq L :=
    (faithfulSMul_iff_algebraMap_injective Bq L).mpr Subtype.val_injective
  have : IsFractionRing Bq L := IsFractionRing.of_field Bq L (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have hmemA' : ∀ x : L, x ∈ A' ↔ IsIntegral Bq x := fun x => by
    rw [← SetLike.mem_coe, hA']; rfl

  have hθA' : ∀ x ∈ A', θ x ∈ A' := by
    intro x hx
    have hx' : x ∈ integralClosure Bq L := (hmemA' x).mp hx
    have := Algebra.seidenbergDerivationIntegralClosure.{u, u, u}.1 k Bq L θ (fun a => ⟨⟨θ a, hθB a a.2⟩, rfl⟩) x hx'
    exact (hmemA' _).mpr this
  have hBA' : ∀ x ∈ Bq, x ∈ A' := fun x hx => (hmemA' x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : Bq)))

  have hS : ∀ z : L, 0 ≤ μ z ↔ z ∈ localizationSet k A' P := fun z => by
    rw [← hμ.1]; rfl
  have h1P : (1 : A') ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have hA'O : ∀ x ∈ A', 0 ≤ μ x := fun x hx => (hS x).mpr ⟨⟨x, hx⟩, 1, h1P, by simp⟩

  let S : Subring L :=
    { carrier := {z | 0 ≤ μ z}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *; exact add_nonneg hx hy
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => le_trans (le_min hx hy) (μ.map_add x y)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa [AddValuation.map_neg] using hx }
  have hSmem : ∀ z, z ∈ S ↔ 0 ≤ μ z := fun z => Iff.rfl
  have hkS : ∀ c : k, algebraMap k L c ∈ S := fun c => hA'O _ (hBA' _ (Bq.algebraMap_mem c))

  have hθS : ∀ z ∈ S, θ z ∈ S := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (hS z).mp hz
    have hb0 : (b : L) ≠ 0 := by
      intro h
      apply hb
      have : b = 0 := Subtype.ext (by simpa using h)
      rw [this]; exact P.zero_mem
    refine (hS _).mpr ⟨b * ⟨θ a, hθA' _ a.2⟩ - a * ⟨θ b, hθA' _ b.2⟩, b * b,
      fun h => hb ((hP.mem_or_mem h).elim id id), ?_⟩
    push_cast
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp

  have hfA' : fπ ∈ A' := hBA' _ hfB
  have hfμ0 : 0 ≤ μ fπ := hA'O _ hfA'
  have hfμpos : 0 < μ fπ := by
    refine lt_of_le_of_ne hfμ0 (fun h => ?_)
    have hinv : 0 ≤ μ fπ⁻¹ := by rw [AddValuation.map_inv, ← h, neg_zero]
    obtain ⟨a, b, hb, hab⟩ := (hS _).mp hinv
    apply hb
    have hbL : (b : L) ≠ 0 := fun h => by
      rw [h, div_zero] at hab; exact inv_ne_zero hf0 hab
    rw [eq_div_iff hbL] at hab
    have hb0 : (b : L) = fπ * a := by
      rw [← hab, ← mul_assoc, mul_inv_cancel₀ hf0, one_mul]
    have : b = ⟨fπ, hfA'⟩ * a := Subtype.ext (by simpa using hb0)
    rw [this]
    exact P.mul_mem_right _ (hfP ⟨fπ, hfA'⟩ rfl)
  obtain ⟨a', ha'⟩ := WithTop.ne_top_iff_exists.mp ((μ.ne_top_iff).mpr hf0)
  have ha'pos : 0 < a' := by rw [← ha'] at hfμpos; exact_mod_cast hfμpos
  lift a' to ℕ using ha'pos.le with a
  have ha0 : a ≠ 0 := by exact_mod_cast ha'pos.ne'
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((μ.ne_top_iff).mpr hf)

  set p := b.toNat
  set q := (-b).toNat
  have hpq : (p : ℤ) - q = b := by omega
  set g := f ^ a * fπ ^ q / fπ ^ p with hg
  have hfπ0 := hf0
  have hg0 : g ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hfπ0)) (pow_ne_zero _ hfπ0)
  have hμg : μ g = 0 := by
    rw [hg, AddValuation.map_div, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
      AddValuation.map_pow, ← hb, ← ha']
    have e : (((a • b + q • (a : ℤ) - p • (a : ℤ) : ℤ)) : WithTop ℤ) = 0 := by
      rw [WithTop.coe_eq_zero]; simp only [nsmul_eq_mul]; rw [← hpq]; ring
    rw [← e]
    simp only [WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_add, WithTop.coe_nsmul]
  have hgS : g ∈ S := (hSmem g).mpr hμg.ge
  have hginvS : g⁻¹ ∈ S := (hSmem _).mpr (by rw [AddValuation.map_inv, hμg, neg_zero])
  have hℓg : θ g * g⁻¹ ∈ S := S.mul_mem (hθS g hgS) hginvS
  obtain ⟨c, hcB, hc⟩ := hθf
  have hℓπ : θ fπ * fπ⁻¹ ∈ S := by
    rw [hc, mul_comm fπ c, mul_assoc, mul_inv_cancel₀ hfπ0, mul_one]
    exact hA'O _ (hBA' _ hcB)

  have hkey : (a : L) * (θ f * f⁻¹) = θ g * g⁻¹ + ((p : L) - q) * (θ fπ * fπ⁻¹) := by
    rw [hg, derivation_logDer_div θ (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hfπ0)) (pow_ne_zero _ hfπ0),
      derivation_logDer_mul θ (pow_ne_zero _ hf) (pow_ne_zero _ hfπ0), derivation_logDer_pow θ hf, derivation_logDer_pow θ hfπ0,
      derivation_logDer_pow θ hfπ0]
    ring
  have hnat : ∀ n : ℕ, (n : L) ∈ S := fun n => by
    have := hkS (n : k); rwa [map_natCast] at this
  have haℓ : (a : L) * (θ f * f⁻¹) ∈ S := by
    rw [hkey]
    exact S.add_mem hℓg (S.mul_mem (S.sub_mem (hnat p) (hnat q)) hℓπ)
  have hℓf : θ f * f⁻¹ ∈ S := by
    have hak : (a : k) ≠ 0 := by exact_mod_cast ha0
    have := S.mul_mem (hkS ((a : k)⁻¹)) haℓ
    rwa [map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ (by
      rw [← map_natCast (algebraMap k L)]; exact (map_ne_zero _).mpr hak), one_mul] at this
  have : θ f = (θ f * f⁻¹) * f := by field_simp
  rw [this, AddValuation.map_mul]
  exact le_add_of_nonneg_left ((hSmem _).mp hℓf)

end Foliation.Curves.GlobalStep
