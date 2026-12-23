module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk96 : stripCertificateChunkCheck30 3 stripCertificate3 24576 = true := by
  decide +kernel

theorem stripCertificate3_chunk97 : stripCertificateChunkCheck30 3 stripCertificate3 24832 = true := by
  decide +kernel

theorem stripCertificate3_chunk98 : stripCertificateChunkCheck30 3 stripCertificate3 25088 = true := by
  decide +kernel

theorem stripCertificate3_chunk99 : stripCertificateChunkCheck30 3 stripCertificate3 25344 = true := by
  decide +kernel

theorem stripCertificate3_chunk100 : stripCertificateChunkCheck30 3 stripCertificate3 25600 = true := by
  decide +kernel

theorem stripCertificate3_chunk101 : stripCertificateChunkCheck30 3 stripCertificate3 25856 = true := by
  decide +kernel

theorem stripCertificate3_chunk102 : stripCertificateChunkCheck30 3 stripCertificate3 26112 = true := by
  decide +kernel

theorem stripCertificate3_chunk103 : stripCertificateChunkCheck30 3 stripCertificate3 26368 = true := by
  decide +kernel

end HalvingLines
