module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk96 : stripCertificateChunkCheck30 1 stripCertificate1 24576 = true := by
  decide +kernel

theorem stripCertificate1_chunk97 : stripCertificateChunkCheck30 1 stripCertificate1 24832 = true := by
  decide +kernel

theorem stripCertificate1_chunk98 : stripCertificateChunkCheck30 1 stripCertificate1 25088 = true := by
  decide +kernel

theorem stripCertificate1_chunk99 : stripCertificateChunkCheck30 1 stripCertificate1 25344 = true := by
  decide +kernel

theorem stripCertificate1_chunk100 : stripCertificateChunkCheck30 1 stripCertificate1 25600 = true := by
  decide +kernel

theorem stripCertificate1_chunk101 : stripCertificateChunkCheck30 1 stripCertificate1 25856 = true := by
  decide +kernel

theorem stripCertificate1_chunk102 : stripCertificateChunkCheck30 1 stripCertificate1 26112 = true := by
  decide +kernel

theorem stripCertificate1_chunk103 : stripCertificateChunkCheck30 1 stripCertificate1 26368 = true := by
  decide +kernel

end HalvingLines
