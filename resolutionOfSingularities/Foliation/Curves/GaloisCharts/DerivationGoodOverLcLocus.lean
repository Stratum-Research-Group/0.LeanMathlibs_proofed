import Foliation.Curves.GaloisCharts.GoodDerivationEssentiallyEtale
import Foliation.Curves.GaloisCharts.ChartMembersOverLcLocus
import Foliation.Curves.GaloisCharts.GaloisChartEtaleWhereUnit

open Foliation.Statement.CompleteModels IsLocalRing

universe u

namespace Foliation.Curves.GaloisCharts

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_of_pow_mem_of_dominates (A : Subalgebra k K) (P : Ideal A) (OX : Subalgebra k K) (hOX : (OX : Set K) = localizationSet k A P)
    (O : Subalgebra k L) (hDO : integralClosureIn k A L ≤ O) (hle : ∀ s ∈ OX, algebraMap K L s ∈ O)
    {m : ℕ} (hm : 0 < m) {x : L} {y : K} (hy : y ∈ OX) (hx : x ^ m = algebraMap K L y) : x ∈ O := by
  have hy' : y ∈ localizationSet k A P := by rw [← hOX]; exact hy
  obtain ⟨a, b, hb, hab⟩ := hy'
  have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_notMem hb
  set z : L := algebraMap K L (b : K) * x with hz
  have hzm : z ^ m = algebraMap A L (b ^ (m - 1) * a) := by
    change z ^ m = algebraMap K L ((b : K) ^ (m - 1) * (a : K))
    rw [hz, mul_pow, hx, hab, ← map_pow, ← map_mul]
    congr 1
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  have hzi : IsIntegral A z := IsIntegral.of_pow hm (by rw [hzm]; exact isIntegral_algebraMap)
  have hzO : z ∈ O := hDO (show z ∈ integralClosure A L from hzi)
  have hbi : (b : K)⁻¹ ∈ OX := by
    rw [← SetLike.mem_coe, hOX]; exact ⟨1, b, hb, by simp⟩
  have hx' : x = z * algebraMap K L (b : K)⁻¹ := by
    rw [hz, map_inv₀, mul_comm (algebraMap K L _) x, mul_assoc,
      mul_inv_cancel₀ ((map_ne_zero _).mpr hb0), mul_one]
  rw [hx']
  exact O.mul_mem hzO (hle _ hbi)

theorem chartDerivationGoodOverLcLocus_of_goodTransfer : ChartDerivationGoodOverLcLocus.{u} := by
  intro R hR k K L _ _ _ _ _ _ _ _ D hD sX AX sW AW m hW hXs A G l hA g ζ hch hDt δ hδ O hO OX hOX hdom hlc
  have hOA := isLocalRingOfPiece_piece_of_resolutionMember_dominates_lcLocus hD hW hA hch hR hDt hO hOX hlc hdom
  obtain ⟨Q, hQ, hOQ, hres⟩ := resolutionMember_eq_localization_of_dominates_lcLocus hD hW hXs hA hch hR hDt hO hOX hlc hdom
  obtain ⟨hGX, hGiX⟩ := pieceEquation_isUnit_of_lcLocus hD hW hA hOX hlc hOA
  have hG0 : G ≠ 0 := (hA.2.2.2.2.1 OX hOA).1
  obtain ⟨P, hP, hOXP⟩ := hOA
  haveI := hP
  haveI := hQ
  have hGP : G ∈ localizationSet k A P := by rw [← hOXP]; exact hGX
  have hGiP : G⁻¹ ∈ localizationSet k A P := by rw [← hOXP]; exact hGiX
  obtain ⟨f, hfP, het⟩ := integralClosureEtaleWhereEquationUnit k K L A hA.1 hA.2.1 hA.2.2.1 m G g ζ hch P hP hGP hGiP

  obtain ⟨l', hgen', hgood'⟩ := hlc
  have hgen : IsLocalGeneratorAt k D OX l :=
    hA.2.2.2.2.2.2 OX ⟨P, hP, hOXP⟩ OX hOX ⟨subset_rfl, fun _ _ => Iff.rfl⟩
  have hl0 : l ≠ 0 := hA.2.2.2.2.2.1
  obtain ⟨c, hc, hlc⟩ := hgen'.2 l hgen.1
  obtain ⟨c', hc', hlc'⟩ := hgen.2 l' hgen'.1
  have hcc : c * c' = 1 := by
    have h1 : l = (c * c') * l := by rw [mul_assoc, ← hlc', ← hlc]
    have h2 : (c * c' - 1) * l = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hl0)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcc
  have hci : c⁻¹ ∈ OX := by rw [inv_eq_of_mul_eq_one_right hcc]; exact hc'

  have hDO : integralClosureIn k A L ≤ O := fun a ha => by
    rw [← SetLike.mem_coe, hOQ]
    exact ⟨⟨a, ha⟩, 1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  have hle : ∀ s ∈ OX, algebraMap K L s ∈ O := fun s hs => by
    rw [← hres] at hs; exact mem_comapBaseField'.mp hs

  have hm : 0 < m := hch.2.2.1
  have hgm : g ^ m = algebraMap K L G := hch.2.2.2.1
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hgm
    exact hG0 ((map_eq_zero _).mp hgm.symm)
  have hgO : g ∈ O := mem_of_pow_mem_of_dominates A P OX hOXP O hDO hle hm hGX hgm
  have hgiO : g⁻¹ ∈ O := mem_of_pow_mem_of_dominates A P OX hOXP O hDO hle hm hGiX (by rw [inv_pow, hgm, map_inv₀])

  let θ : Derivation k K K := l' • D
  have hθa : ∀ a, θ a = l' * D a := fun a => by simp [θ]
  have hθ : ∀ a ∈ OX, θ a ∈ OX := fun a ha => by rw [hθa]; exact hgen'.1 a ha
  have hgoodθ : IsLogCanonicalAt k OX ⇑θ := by
    have : (⇑θ : K → K) = fun a => l' * D a := funext hθa
    rw [this]; exact hgood'
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero _).mpr hc0
  let w : L := g * algebraMap K L c⁻¹
  let V : Derivation k L L := w • δ
  have hV : ∀ a : K, V (algebraMap K L a) = algebraMap K L (θ a) := fun a => by
    change w * δ (algebraMap K L a) = _
    rw [hδ, hθa, hlc]
    simp only [w, map_mul, map_inv₀]
    field_simp
  obtain ⟨hVO, hVgood⟩ := isLogCanonicalAt_transfer_of_awayMap_etale A P OX hOXP Q O hOQ hres f hfP het θ hθ hgoodθ V hV

  let u : L := g⁻¹ * algebraMap K L c
  have huO : u ∈ O := O.mul_mem hgiO (hle c hc)
  have hwO : w ∈ O := O.mul_mem hgO (hle _ hci)
  have huw : u * w = 1 := by
    simp only [u, w, map_inv₀]
    field_simp
  haveI := hch.2.1
  have hsep : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  have hFU : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hδV : δ = u • V := by
    refine derivation_ext_of_formallyUnramified (R := k) (S := K) (T := L) (M := L) δ (u • V) fun a => ?_
    change δ (algebraMap K L a) = u * (w * δ (algebraMap K L a))
    rw [← mul_assoc, huw, one_mul]
  have hδO : ∀ a ∈ O, δ a ∈ O := fun a ha => by
    rw [hδV]; exact O.mul_mem huO (hVO a ha)

  letI : Algebra (integralClosureIn k A L) O := (Subalgebra.inclusion hDO).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime O Q :=
    Statement.isLocalization_of_localizationSet (integralClosureIn k A L) Q O hOQ hDO
  haveI : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O Q
  let VO := derivationRestrictSubalgebra O V hVO
  have hgV : Statement.RankOne.IsLogCanonical k VO :=
    (good_maximalIdeal_iff_isGood VO).mp ((isLogCanonicalAt_iff_good O V VO (fun _ => rfl)).mp hVgood)
  have huU : IsUnit (⟨u, huO⟩ : O) := by
    rw [isUnit_iff_coe_inv_mem]
    refine ⟨fun h => ?_, ?_⟩
    · have : u * w = 0 := by change u * w = 0; rw [show u = 0 from h, zero_mul]
      rw [huw] at this; exact one_ne_zero this
    · change u⁻¹ ∈ O
      rw [inv_eq_of_mul_eq_one_right huw]; exact hwO
  have hgu := Local.Uniformization.isGood_smul_of_isUnit VO _ huU hgV
  refine (isLogCanonicalAt_iff_good O δ ((⟨u, huO⟩ : O) • VO) fun z => ?_).mpr ((good_maximalIdeal_iff_isGood _).mpr hgu)
  rw [hδV]
  rfl

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

theorem chartDerivationGoodOverLcLocus : ChartDerivationGoodOverLcLocus.{u} := chartDerivationGoodOverLcLocus_of_goodTransfer

end Foliation.Curves.GaloisCharts
