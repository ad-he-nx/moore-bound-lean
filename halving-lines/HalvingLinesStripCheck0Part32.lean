module

public import HalvingLinesStripData0

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate0_chunk256 : stripCertificateChunkCheck30 0 stripCertificate0 65536 = true := by
  decide +kernel

theorem stripCertificate0_chunk257 : stripCertificateChunkCheck30 0 stripCertificate0 65792 = true := by
  decide +kernel

theorem stripCertificate0_chunk258 : stripCertificateChunkCheck30 0 stripCertificate0 66048 = true := by
  decide +kernel

theorem stripCertificate0_chunk259 : stripCertificateChunkCheck30 0 stripCertificate0 66304 = true := by
  decide +kernel

theorem stripCertificate0_chunk260 : stripCertificateChunkCheck30 0 stripCertificate0 66560 = true := by
  decide +kernel

theorem stripCertificate0_chunk261 : stripCertificateChunkCheck30 0 stripCertificate0 66816 = true := by
  decide +kernel

theorem stripCertificate0_chunk262 : stripCertificateChunkCheck30 0 stripCertificate0 67072 = true := by
  decide +kernel

end HalvingLines
