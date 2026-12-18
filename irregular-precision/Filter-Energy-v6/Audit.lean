import AveragedKernel
import BandEnergy
import BinEnergy
import BinMass
import BlockApplication
import BlockPartition
import BlockSquare
import BoundResponse
import BudgetEnergy
import CappedInnovation
import ChainAC
import ChainExperiment
import ChainGate
import ChainInnovation
import ChainSignal
import ChainTail
import ChannelKernel
import ChannelOscillation
import ChannelStep
import ClassBounds
import ClassCancel
import ClassHistory
import ClassMajorant
import ClassRange
import ClassSpread
import ClassSum
import ClippedKernel
import CompleteClass
import ConditionalOutcome
import CutEnergy
import CutPast
import CutSpread
import CutUpdate
import DecayEstimate
import DecayWeight
import Dilation
import DirectKernel
import DirectResponse
import EnergyDecay
import ExperimentBound
import FiberSum
import FiberUpdate
import FilterAdvance
import FilterChain
import FilterData
import FilterIteration
import FilterLimit
import FilterMeasurable
import FilterPath
import FirstCost
import FirstDelta
import FreshCost
import FreshLetter
import FreshReadout
import HarmonicEnergy
import HistoryEnergy
import HistoryLaw
import HistoryTransfer
import InnovationTail
import IntegrateSquare
import JointCylinder
import JointFilter
import JointSaturation
import KernelEnergy
import LabelPartition
import LatentTilt
import LetterCancel
import LetterTilt
import LinearBlock
import LinearClass
import LiveMeasurable
import LivePrefixUse
import LiveRecord
import LogBins
import LogInput
import LogOscillation
import MaskedAC
import MassChange
import MatchedBound
import MatchedMass
import ModeEnergy
import ObservableComparison
import ObservableSuffix
import OneCopy
import OnlinePath
import OpeningBound
import Overhead
import PairRefresh
import PairReset
import PairValue
import PeriodicEnergy
import PrefixCancel
import ProductBlock
import ProductChannel
import ProductLikelihood
import ProfileCover
import ProfileMass
import RandomSpread
import RawIntegral
import RawSteps
import Reading
import ReadingUnit
import RealInnovation
import RecordBound
import ReportAverage
import ReportsStep
import ReportSystem
import ResetEnergy
import ResetIdentity
import ResetJensen
import ResidualCoeff
import ResidualEnergy
import ResponseFatou
import RetainedIdentity
import RetentionRecursion
import RetentionStep
import SampledEnergy
import ScalarInnovation
import SectionEnergy
import SeedIdentity
import SeedOpening
import SeedReset
import SeedTilt
import ShiftedEnergy
import SplitWords
import SpreadTest
import SpreadTransition
import SpreadUpdate
import StartBound
import Startup
import StepFourier
import StreamBlock
import StreamBound
import StreamIdentity
import TailLaw
import TerminalProfile
import TotalEnergy
import TotalProfile
import TotalTransition
import TraceEvent
import TraceSum
import TripleRefresh
import TrueGate
import UniformChain
import WaveLimit
import WaveResponse

#print axioms Irregular.intervalWave_measurable
#print axioms Irregular.averaged_kernel
#print axioms Irregular.continuous_band
#print axioms Irregular.tile_bound
#print axioms Irregular.band_plancherel
#print axioms Irregular.single_bin_energy
#print axioms Irregular.total_bin_energy
#print axioms Irregular.bin_density_mass
#print axioms Irregular.total_bin_mass
#print axioms Irregular.posterior_bin
#print axioms Irregular.splice_preserves
#print axioms Irregular.integrate_history
#print axioms Irregular.FilterChain.block_before
#print axioms Irregular.FilterChain.block_cover
#print axioms Irregular.FilterChain.block_product
#print axioms Irregular.block_square
#print axioms Irregular.read_bound
#print axioms Irregular.scalar_response_bound
#print axioms Irregular.FilterBlock.budgetWeighted_measurable
#print axioms Irregular.FilterBlock.budget_energy
#print axioms Irregular.capped_innovation
#print axioms Irregular.FilterChain.chain_absolute_continuity
#print axioms Irregular.FilterChain.Reports.live_event
#print axioms Irregular.FilterChain.entering_mass
#print axioms Irregular.FilterChain.gate_measurable
#print axioms Irregular.FilterChain.gate_bound
#print axioms Irregular.FilterChain.selected_bound
#print axioms Irregular.FilterChain.outgoing_eq
#print axioms Irregular.FilterChain.outgoing_mass
#print axioms Irregular.FilterChain.innovation_measurable
#print axioms Irregular.FilterChain.innovation_refresh
#print axioms Irregular.FilterChain.innovation_square
#print axioms Irregular.FilterChain.Budget.signal_measurable
#print axioms Irregular.FilterChain.Budget.signal_nonneg
#print axioms Irregular.FilterChain.Budget.signal_mean
#print axioms Irregular.FilterChain.Budget.letters_prob
#print axioms Irregular.FilterChain.Budget.signal_block
#print axioms Irregular.FilterChain.Budget.signal_product
#print axioms Irregular.FilterChain.innovation_bound
#print axioms Irregular.FilterChain.innovation_series
#print axioms Irregular.channel_kernel
#print axioms Irregular.periodic_oscillation
#print axioms Irregular.channel_oscillation
#print axioms Irregular.intervalWave_periodic
#print axioms Irregular.intervalWave_eq
#print axioms Irregular.intervalWave_mean
#print axioms Irregular.centered_mean
#print axioms Irregular.cap_iff
#print axioms Irregular.capped_class_bounds
#print axioms Irregular.class_cancel
#print axioms Irregular.class_cut_measurable
#print axioms Irregular.class_history
#print axioms Irregular.ClassPath.start_majorant
#print axioms Irregular.ClassPath.delta_majorant
#print axioms Irregular.class_index_mem
#print axioms Irregular.sum_classOutput
#print axioms Irregular.class_spread
#print axioms Irregular.class_sum_bound
#print axioms Irregular.classWords_card
#print axioms Irregular.classWords_zero
#print axioms Irregular.classWords_empty
#print axioms Irregular.clipped_kernel
#print axioms Irregular.completed_class
#print axioms Irregular.conditional_tail
#print axioms Irregular.conditional_singular
#print axioms Irregular.through_measurable
#print axioms Irregular.cut_measurable
#print axioms Irregular.survived_iff
#print axioms Irregular.cut_energy
#print axioms Irregular.cut_past
#print axioms Irregular.cut_spread_int
#print axioms Irregular.cut_nonneg
#print axioms Irregular.cut_first
#print axioms Irregular.cut_update
#print axioms Irregular.cut_final_class
#print axioms Irregular.decay_estimate
#print axioms Irregular.weight_bounds
#print axioms Irregular.weight_square
#print axioms Irregular.periodic_dilation_memLp
#print axioms Irregular.periodic_dilation_bound
#print axioms Irregular.response_L2_limit
#print axioms Irregular.direct_kernel
#print axioms Irregular.kernel_majorant
#print axioms Irregular.direct_response
#print axioms Irregular.FilterChain.total_decay
#print axioms Irregular.innovation_of_square
#print axioms Irregular.FilterChain.rejected_measurable
#print axioms Irregular.FilterChain.rejected_contains
#print axioms Irregular.FilterChain.Reports.event_bound
#print axioms Irregular.fiber_sum
#print axioms Irregular.fiber_update
#print axioms Irregular.FilterBlock.result_congr
#print axioms Irregular.FilterBlock.result_regular
#print axioms Irregular.FilterBlock.advance_splice
#print axioms Irregular.Incoming.energy_nonneg
#print axioms Irregular.FilterChain.price_nonneg
#print axioms Irregular.FilterChain.cost_bound
#print axioms Irregular.FilterChain.profile_eq
#print axioms Irregular.FilterChain.profile_bound
#print axioms Irregular.Incoming.slice
#print axioms Irregular.FilterBlock.frozen_bound
#print axioms Irregular.FilterBlock.advance_bound
#print axioms Irregular.truncation_inequality
#print axioms Irregular.filter_limit
#print axioms Irregular.FilterBlock.measurable_spread
#print axioms Irregular.FilterBlock.measurable_change
#print axioms Irregular.FilterBlock.measurable_initial
#print axioms Irregular.FilterBlock.measurable_online
#print axioms Irregular.FilterBlock.measurable_level
#print axioms Irregular.FilterBlock.measurable_delta
#print axioms Irregular.FilterBlock.result_measurable
#print axioms Irregular.first_cost
#print axioms Irregular.first_delta_bound
#print axioms Irregular.fresh_nonneg
#print axioms Irregular.fresh_measurable
#print axioms Irregular.fresh_square_eq
#print axioms Irregular.fresh_letter_average
#print axioms Irregular.finite_readout
#print axioms Irregular.fresh_readout
#print axioms Irregular.harmonic_pointwise
#print axioms Irregular.harmonic_energy
#print axioms Irregular.channel_fresh_bound
#print axioms Irregular.history_energy
#print axioms Irregular.FilterChain.coord_measurable
#print axioms Irregular.FilterChain.traced_zero
#print axioms Irregular.FilterChain.traced_step
#print axioms Irregular.FilterChain.traced_test
#print axioms Irregular.FilterChain.Reports.history_law
#print axioms Irregular.history_transfer
#print axioms Irregular.innovation_summable
#print axioms Irregular.innovation_tail
#print axioms Irregular.innovation_partial
#print axioms Irregular.integrate_square
#print axioms Irregular.refresh_square
#print axioms Irregular.finiteSideEvent_ring
#print axioms Irregular.finiteSideEvent_generate
#print axioms Irregular.joint_cylinder_variation
#print axioms Irregular.joint_suffix_ac
#print axioms Irregular.joint_filter_limit
#print axioms Irregular.measurable_sideDrop
#print axioms Irregular.measurable_jointSat
#print axioms Irregular.jointSat_suffix
#print axioms Irregular.jointSat_null
#print axioms Irregular.square_measurable
#print axioms Irregular.kernel_energy
#print axioms Irregular.intervalWave_label
#print axioms Irregular.partition_length
#print axioms Irregular.label_likelihood_measurable
#print axioms Irregular.label_oscillation
#print axioms Irregular.latent_likelihood
#print axioms Irregular.latent_tilt
#print axioms Irregular.letter_average
#print axioms Irregular.letter_cancel
#print axioms Irregular.letter_cancel_eq
#print axioms Irregular.letter_tilt
#print axioms Irregular.linear_block
#print axioms Irregular.linear_block_sharp
#print axioms Irregular.linear_class
#print axioms Irregular.FilterChain.jointLive_measurable
#print axioms Irregular.FilterChain.jointLive_prefix
#print axioms Irregular.logDensity_measurable
#print axioms Irregular.logDensity_integrable
#print axioms Irregular.logDensity_bounds
#print axioms Irregular.log_bin_mass
#print axioms Irregular.log_density
#print axioms Irregular.log_bins_disjoint
#print axioms Irregular.log_bins_pairwise
#print axioms Irregular.log_response
#print axioms Irregular.log_input_energy
#print axioms Irregular.log_oscillation
#print axioms Irregular.measurableSet_finiteChangeSat
#print axioms Irregular.measurable_legal
#print axioms Irregular.legal_sat_null
#print axioms Irregular.finiteChangeSat_suffix
#print axioms Irregular.cylinder_variation
#print axioms Irregular.masked_suffix_ac
#print axioms Irregular.change_measurable
#print axioms Irregular.change_bound
#print axioms Irregular.FilterChain.cost_succ
#print axioms Irregular.FilterChain.delta_bound
#print axioms Irregular.FilterChain.mass_identification
#print axioms Irregular.scaled_band
#print axioms Irregular.mode_energy
#print axioms Irregular.FilterChain.observable_comparison
#print axioms Irregular.FilterChain.Reports.suffix_bound
#print axioms Irregular.letter_one_copy
#print axioms Irregular.one_copy_energy
#print axioms Irregular.ClassPath.online_past
#print axioms Irregular.ClassPath.online_pos
#print axioms Irregular.ClassPath.online_int
#print axioms Irregular.ClassPath.output_level
#print axioms Irregular.ClassPath.level_update
#print axioms Irregular.FilterChain.opening_measurable
#print axioms Irregular.FilterChain.opening_bound
#print axioms Irregular.FilterChain.overhead
#print axioms Irregular.swap_second
#print axioms Irregular.pair_refresh
#print axioms Irregular.BTest.pull
#print axioms Irregular.pair_reset
#print axioms Irregular.reroll_preserves
#print axioms Irregular.reroll_int
#print axioms Irregular.FiniteMass.section_int
#print axioms Irregular.pair_product_int
#print axioms Irregular.pair_value_int
#print axioms Irregular.BTest.mul
#print axioms Irregular.periodic_energy
#print axioms Irregular.log_signal_int
#print axioms Irregular.resample_letter
#print axioms Irregular.resample_integral
#print axioms Irregular.prefix_cancel
#print axioms Irregular.product_block
#print axioms Irregular.channel_measurable
#print axioms Irregular.channel_event
#print axioms Irregular.log_test
#print axioms Irregular.test_suffix
#print axioms Irregular.test_likelihood
#print axioms Irregular.FilterChain.covers_range
#print axioms Irregular.FilterChain.profile_zero
#print axioms Irregular.FilterChain.profile_outside
#print axioms Irregular.FilterChain.profile_mass
#print axioms Irregular.FilterChain.terminal_mass
#print axioms Irregular.random_spread
#print axioms Irregular.FilterChain.incoming_int
#print axioms Irregular.FilterChain.raw_int
#print axioms Irregular.FilterChain.letter_int
#print axioms Irregular.FilterChain.raw_sum
#print axioms Irregular.FilterChain.raw_nonneg
#print axioms Irregular.FilterChain.raw_step
#print axioms Irregular.FilterChain.raw_first
#print axioms Irregular.read_square
#print axioms Irregular.read_measurable
#print axioms Irregular.reading_nonnull
#print axioms Irregular.reading_unit
#print axioms Irregular.spread_mass
#print axioms Irregular.centered_mass
#print axioms Irregular.real_innovation
#print axioms Irregular.FilterChain.record_bound
#print axioms Irregular.report_integral
#print axioms Irregular.report_average
#print axioms Irregular.FilterChain.outgoing_past
#print axioms Irregular.FilterChain.Reports.selected_observed
#print axioms Irregular.FilterChain.Reports.gate_observed
#print axioms Irregular.FilterChain.Reports.pair_step
#print axioms Irregular.FilterChain.Reports.pull_observed
#print axioms Irregular.FilterChain.Reports.mul_observed
#print axioms Irregular.reset_contraction
#print axioms Irregular.reset_identity
#print axioms Irregular.reset_jensen
#print axioms Irregular.unit_phase
#print axioms Irregular.unit_phase_coeff
#print axioms Irregular.unit_formula
#print axioms Irregular.wave_cont
#print axioms Irregular.wave_periodic
#print axioms Irregular.wave_L2
#print axioms Irregular.wave_coeff
#print axioms Irregular.residual_coeff
#print axioms Irregular.unit_parseval
#print axioms Irregular.residual_energy
#print axioms Irregular.active_ne
#print axioms Irregular.integer_boxes
#print axioms Irregular.unit_L2_limit
#print axioms Irregular.response_fatou
#print axioms Irregular.FilterChain.Reports.retained_identity
#print axioms Irregular.FilterChain.index_unique
#print axioms Irregular.FilterChain.index_next
#print axioms Irregular.FilterChain.retained_recursion
#print axioms Irregular.FilterChain.retention_step
#print axioms Irregular.phase_norm
#print axioms Irregular.phase_coeff
#print axioms Irregular.modulated_L2
#print axioms Irregular.sampled_energy
#print axioms Irregular.scalarResponse_dummy
#print axioms Irregular.scalar_oscillation
#print axioms Irregular.scalar_innovation_full
#print axioms Irregular.scalar_innovation
#print axioms Irregular.FilterChain.section_energy
#print axioms Irregular.FilterChain.Seed.start_mass
#print axioms Irregular.FilterChain.eventLift_measurable
#print axioms Irregular.FilterChain.Reports.seed_identity
#print axioms Irregular.FilterChain.Seed.opening_int
#print axioms Irregular.Report.kernel_joint
#print axioms Irregular.seed_reset
#print axioms Irregular.seed_probability
#print axioms Irregular.seed_record
#print axioms Irregular.seed_tilt
#print axioms Irregular.shifted_square
#print axioms Irregular.shifted_energy
#print axioms Irregular.split_words
#print axioms Irregular.extend_snoc
#print axioms Irregular.spread_test
#print axioms Irregular.spread_crude
#print axioms Irregular.spread_transition
#print axioms Irregular.spread_int
#print axioms Irregular.spread_change_int
#print axioms Irregular.spread_telescoping
#print axioms Irregular.spread_square_bound
#print axioms Irregular.start_bound
#print axioms Irregular.startup
#print axioms Irregular.step_memLp
#print axioms Irregular.step_fourier_estimate
#print axioms Irregular.step_fourier_bound
#print axioms Irregular.step_fourier_zero
#print axioms Irregular.stream_block
#print axioms Irregular.stream_bound
#print axioms Irregular.stream_identity
#print axioms Irregular.completed_representative
#print axioms Irregular.tail_trivial_of_ac
#print axioms Irregular.masked_tail_zero_one
#print axioms Irregular.terminal_measurable
#print axioms Irregular.terminal_congr
#print axioms Irregular.FilterChain.historyTerm_zero
#print axioms Irregular.FilterChain.weightedTotal_eq
#print axioms Irregular.FilterChain.historyTerm_measurable
#print axioms Irregular.FilterChain.costEnvelope_nonneg
#print axioms Irregular.FilterChain.historyTerm_bound
#print axioms Irregular.FilterChain.total_bound
#print axioms Irregular.FilterChain.weighted_eq
#print axioms Irregular.FilterChain.raw_joint
#print axioms Irregular.FilterChain.raw_support
#print axioms Irregular.FilterChain.raw_past
#print axioms Irregular.FilterChain.raw_spread_int
#print axioms Irregular.FilterChain.extend_profile
#print axioms Irregular.FilterChain.total_transition
#print axioms Irregular.FilterChain.pair_gate
#print axioms Irregular.FilterChain.retained_sum
#print axioms Irregular.FilterChain.Reports.history_event
#print axioms Irregular.FilterChain.selected_value
#print axioms Irregular.FilterChain.safe_replace
#print axioms Irregular.FilterChain.traced_live
#print axioms Irregular.FilterChain.traced_sum
#print axioms Irregular.double_refresh
#print axioms Irregular.refresh_right
#print axioms Irregular.triple_refresh
#print axioms Irregular.FilterChain.gate_zero
#print axioms Irregular.FilterChain.gate_zero_factor
#print axioms Irregular.FilterChain.gate_eq
#print axioms Irregular.FilterChain.budget_cost
#print axioms Irregular.FilterChain.budget_series
#print axioms Irregular.FilterChain.restart_limit
#print axioms Irregular.oscillatory_energy
#print axioms Irregular.wave_response
#print axioms Irregular.response_limit
#print axioms Irregular.response_bound
